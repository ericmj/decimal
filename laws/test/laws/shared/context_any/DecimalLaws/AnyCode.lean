module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Pure
public import DecimalLaws.AnyModel

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The rounding code under a context with any precision and rounding mode:
`increment?/5` is `incC`, `precision/5` rounds a coefficient of more than `P`
digits to `rndC` (`precision_any`), `exponent_limits/5` keeps a normal rounded
result (`exponent_limits_keep_any`) and hands one whose adjusted exponent a
carry lifted to emin to `subnormal/3` (`exponent_limits_tiny_any`), which
rounds the unrounded value at etiny (`subnormal_any`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem pure_bool (b : Bool) : (pure (boolT b) : Except Exception Term) = .ok (boolT b) := rfl

theorem boolT_ok_congr {a b : Bool} (h : a = true ↔ b = true) :
    (Except.ok (boolT a) : Except Exception Term) = .ok (boolT b) := by
  rw [Bool.eq_iff_iff.mpr h]

theorem rem2_nat (k : Nat) :
    Erlang.erlang.«rem/2» (.integer k) (.integer 2) = .ok (.integer ((k % 2 : Nat) : Int)) :=
  rem_nat k 2 (by omega)

theorem div10_nat (k : Nat) :
    Erlang.erlang.«div/2» (.integer k) (.integer 10) = .ok (.integer ((k / 10 : Nat) : Int)) :=
  div_nat k 10 (by omega)

theorem increment_any (m : Mode) (s : Int) (kept g : Nat) (r : Bool) :
    «increment?/5» (.atom m.name) (.integer s) (.integer kept) (.integer g) (boolT r) =
      .ok (boolT (incC m s kept g r)) := by
  cases m
  · rfl
  · simp only [Mode.name]; rw [«increment?/5»]; simp only [cmp_ge, incC]
    apply boolT_ok_congr; simp <;> omega
  · by_cases g5 : g = 5
    · subst g5
      show «increment?/5» (.atom "half_even") (.integer s) (.integer kept) (.integer 5) (boolT r) = _
      rw [«increment?/5»]
      simp only [incC, ite_true, pure_bool, rem2_nat kept, Lynx.Except.ok_bind, cmp_eq]
      cases r
      · simp only [boolT_false, Lynx.Except.orElse, Bool.false_or]
        apply boolT_ok_congr; simp <;> omega
      · rfl
    · simp only [Mode.name]; rw [«increment?/5»]
      · simp only [incC, g5, ite_false, cmp_gt]
        apply boolT_ok_congr; simp <;> omega
      · intros; simp_all; omega
  all_goals
    simp only [Mode.name]; rw [«increment?/5»]
    simp only [incC, cmp_eq, cmp_ne, cmp_gt, pure_bool, orElse_bool, andAlso_bool]
    apply boolT_ok_congr; cases r <;> simp <;> omega

/-- The decimal of a sign, coefficient and exponent triple. -/
abbrev decA (r : Int × Nat × Int) : Term := dec r.1 r.2.1 r.2.2

theorem split_eqA (c drop : Nat) (hd : 1 ≤ drop) (b : Bool) :
    «split_digits/3» (.integer c) (.integer drop) (boolT b) =
      .ok (.tuple #[.integer (c / 10 ^ drop : Nat), .integer (c % 10 ^ drop / 10 ^ (drop - 1) : Nat),
        boolT (b || decide (c % 10 ^ (drop - 1) ≠ 0))]) := by
  rw [«split_digits/3».eq_def]
  split
  · rename_i h; simp at h; omega
  · rename_i h
    have h1 : drop = 1 := by simp at h; omega
    subst h1
    simp [div_nat, rem_nat, Nat.mod_one]
  · rename_i h0 h1
    obtain ⟨m, hm⟩ : ∃ m : Nat, drop = m + 1 := ⟨drop - 1, by omega⟩
    subst hm
    have p := pow10_nat m
    simp only [Erlang.erlang.«-/2_integers», Int.natCast_add, Int.natCast_one, Int.add_sub_cancel, p,
      Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers»]
    have pos : 0 < 10 ^ m := Nat.pos_of_ne_zero (by simp)
    have e1 : ((10:Int) ^ m * 10) = ((10 ^ (m + 1) : Nat) : Int) := by simp [Nat.pow_succ]
    have e2 : ((10:Int) ^ m) = ((10 ^ m : Nat) : Int) := by simp
    have pos1 : 10 ^ (m + 1) ≠ 0 := by simp
    rw [e1, div_nat _ _ pos1, rem_nat _ _ pos1, e2]
    simp only [Lynx.Except.ok_bind, div_nat _ _ (by omega : 10 ^ m ≠ 0), rem_nat _ _ (by omega : 10 ^ m ≠ 0),
      Nat.add_sub_cancel]
    have mm : c % 10 ^ (m + 1) % 10 ^ m = c % 10 ^ m := by
      rw [Nat.pow_succ]; exact Nat.mod_mul_right_mod _ _ _
    rw [mm]
    cases b
    · by_cases z : c % 10 ^ m = 0
      · simp [z]
      · have z' : ¬ ((c % 10 ^ m : Nat) : Int) = 0 := by omega
        have z'' : ¬ (c : Int) % 10 ^ m = 0 := by
          intro h; apply z'; rw [← h]; push_cast; rfl
        simp [z, z', z'', Lynx.Except.orElse, cmp_ne, boolT]
    · simp [Lynx.Except.orElse]

theorem do_precision_any (s : Int) (c P : Nat) (e : Int) (m : Mode) (b : Bool) (hc : P < ndig c) :
    ∃ PS : List String, (PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) ∧
      «do_precision/7» (.integer s) (.integer c) (.integer (ndig c)) (.integer e) (.integer P)
        (.atom m.name) (boolT b) = .ok (.tuple #[decA (rndC P m s c e b), atoms PS, .integer P]) := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, ndig c - P = d := ⟨_, rfl⟩
  have d1 : 1 ≤ d := by omega
  have sd := split_eqA c d d1 b
  rw [«do_precision/7»]
  simp only [min_int, Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind,
    show min (ndig c : Int) P = P by omega, show (ndig c : Int) - P = (d : Int) by omega, sd,
    increment_any, isMember_bool, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool, pow10_nat]
  unfold rndC qC
  rw [hd]
  generalize incC m s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1)) (b || decide (c % 10 ^ (d - 1) ≠ 0)) = inc
  generalize (!decide (((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int) = 0) || (b || decide (c % 10 ^ (d - 1) ≠ 0)))
    = lost
  obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, c / 10 ^ d + (if inc = true then 1 else 0) = q1 := ⟨_, rfl⟩
  have sig : Lynx.Except.guard (Except.ok (boolT (!inc)))
      (fun _ => Except.ok (Term.integer ((c / 10 ^ d : Nat) : Int)))
      (fun _ => Erlang.erlang.«+/2» (Term.integer ((c / 10 ^ d : Nat) : Int)) (Term.integer 1)) =
      Except.ok (Term.integer q1) := by
    rw [← hq1]; cases inc <;> simp [boolT, Lynx.Except.guard_ok]
  rw [sig, hq1]
  simp only [Lynx.Except.ok_bind, cmp_eq]
  have hd10 : ((10:Int) ^ P) = ((10 ^ P : Nat) : Int) := by simp
  rw [hd10]
  by_cases top : q1 = 10 ^ P
  · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = true := by simp [top]
    rw [top']
    simp only [div10_nat]
    subst top
    cases lost
    · exact ⟨["rounded"], Or.inl rfl, by simp [boolT, atoms, dec, decA]⟩
    · exact ⟨["inexact", "rounded"], Or.inr rfl, by simp [boolT, atoms, dec, decA]⟩
  · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = false := by simp; omega
    rw [top']
    cases lost
    · exact ⟨["rounded"], Or.inl rfl, by simp [boolT, atoms, dec, decA, top]⟩
    · exact ⟨["inexact", "rounded"], Or.inr rfl, by simp [boolT, atoms, dec, decA, top]⟩

theorem precision_any (s : Int) (c : Nat) (e : Int) (digits : Term) (hd : DigitsArg c digits (ndig c))
    (P : Nat) (m : Mode) (b : Bool) (hc : P < ndig c) :
    ∃ PS : List String, (PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) ∧
      «precision/5» (dec s c e) digits (.integer P) (.atom m.name) (boolT b) =
        .ok (.tuple #[decA (rndC P m s c e b), atoms PS, .integer P]) := by
  rw [«precision/5»]
  simp only [dec_keys_coef, dec_keys4, Lynx.Except.pure_eq_ok]
  rw [precision_digits c digits (ndig c) hd]
  have big' : (P : Int) < ndig c := by omega
  simp only [Lynx.Except.ok_bind, cmp_gt, big', decide_true, boolT_true]
  exact do_precision_any s c P e m b hc

theorem etiny_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F) :
    «etiny/1» (.map E) = .ok (.integer (-6143 - P + 1)) := by
  simp [«etiny/1», ck_etiny h]

theorem drop_eqA (c k : Nat) (hk : k ≤ ndig c) (b : Bool) :
    «drop_digits/3» (.integer c) (.integer k) (boolT b) = «split_digits/3» (.integer c) (.integer k) (boolT b) := by
  rw [«drop_digits/3»]
  have : ¬ (ndig c : Int) < k := by omega
  simp only [coef_length_nat, Lynx.Except.ok_bind, cmp_gt, this, decide_false, boolT_false]

/-- The coefficient `subnormal/3` rounds `c` to with `k` digits dropped. -/
def qS (m : Mode) (s : Int) (c k : Nat) (b : Bool) : Nat :=
  c / 10 ^ k + if incC m s (c / 10 ^ k) (c % 10 ^ k / 10 ^ (k - 1)) (b || decide (c % 10 ^ (k - 1) ≠ 0))
    then 1 else 0

theorem subnormal_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F)
    (s : Int) (c : Nat) (e : Int) (b : Bool) (k : Nat) (hk : -6143 - (P : Int) + 1 - e = k) (k1 : 1 ≤ k)
    (kn : k ≤ ndig c) :
    ∃ L : List String, okSigs L ∧
      «subnormal/3» (dec s c e) (boolT b) (.map E) = .ok (.tuple #[dec s (qS m s c k b) (e + k), atoms L]) := by
  rw [«subnormal/3»]
  simp only [dec_keys4, etiny_any h, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», max_int, cmp_eq,
    not_bool, andAlso_bool]
  rw [show max (-6143 - (P : Int) + 1 - e) 0 = (k : Int) by omega]
  have df : (decide ((k : Int) = 0) && !b) = false := by simp; omega
  rw [df]
  simp only [boolT_false, drop_eqA c k kn b, split_eqA c k k1 b, ck_round h, increment_any,
    Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, guard_member_bool]
  unfold qS
  generalize incC m s (c / 10 ^ k) (c % 10 ^ k / 10 ^ (k - 1)) (b || decide (c % 10 ^ (k - 1) ≠ 0)) = inc
  obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, c / 10 ^ k + (if inc = true then 1 else 0) = q1 := ⟨_, rfl⟩
  have sig : (if inc = true then Erlang.erlang.«+/2» (Term.integer ((c / 10 ^ k : Nat) : Int)) (Term.integer 1)
      else Except.ok (Term.integer ((c / 10 ^ k : Nat) : Int))) = Except.ok (Term.integer q1) := by
    rw [← hq1]; cases inc <;> simp
  rw [sig, hq1]
  simp only [Lynx.Except.ok_bind, cmp_eq, cmp_ne, orElse_bool, guard_bool_ne, cmp_gt,
    Erlang.erlang.«+/2_integers»]
  generalize decide ((q1 : Int) = 0) = z
  generalize (!decide (((c % 10 ^ k / 10 ^ (k - 1) : Nat) : Int) = 0) || (b || decide (c % 10 ^ (k - 1) ≠ 0))) = lost
  generalize decide ((0 : Int) < k) = pos
  cases z <;> cases lost <;> cases pos
  · exact ⟨["subnormal"], by simp [okSigs, okSig], by simp [dec, atoms, boolT]⟩
  · exact ⟨["subnormal", "rounded"], by simp [okSigs, okSig], by simp [dec, atoms, boolT]⟩
  · exact ⟨["underflow", "subnormal", "inexact", "rounded"], by simp [okSigs, okSig], by simp [dec, atoms, boolT]⟩
  · exact ⟨["underflow", "subnormal", "inexact", "rounded"], by simp [okSigs, okSig], by simp [dec, atoms, boolT]⟩
  · exact ⟨["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig],
      by simp [dec, atoms, boolT]⟩
  · exact ⟨["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig],
      by simp [dec, atoms, boolT]⟩
  · exact ⟨["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig],
      by simp [dec, atoms, boolT]⟩
  · exact ⟨["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig],
      by simp [dec, atoms, boolT]⟩

theorem exponent_limits_keep_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F)
    (s : Int) (q : Nat) (e : Int) (s0 : Int) (c0 : Nat) (e0 : Int) (b : Bool) (q0 : q ≠ 0)
    (lo : -6143 ≤ e + P - 1) (hi : e + P - 1 ≤ 6144)
    (nt : ¬ (e + P - 1 = -6143 ∧ e0 + ndig c0 - 1 < -6143)) :
    «exponent_limits/5» (dec s q e) (.integer P) (.map E) (dec s0 c0 e0) (boolT b) =
      .ok (.tuple #[dec s q e, atoms []]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ck_struct h,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ck_emax h,
    ck_emin h, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  have hi' : ¬ (6144 : Int) < e + P - 1 := by omega
  have lo' : ¬ e + P - 1 < (-6143 : Int) := by omega
  split
  · rename_i heq; simp at heq; omega
  · by_cases t1 : e + P - 1 = (-6143 : Int)
    · have t2 : ¬ e0 + ndig c0 - 1 < (-6143 : Int) := fun h => nt ⟨by omega, h⟩
      simp [hi', lo', t1, t2, boolT, atoms]
    · simp [hi', lo', t1, boolT, atoms]

theorem exponent_limits_tiny_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F)
    (s : Int) (q : Nat) (e : Int) (s0 : Int) (c0 : Nat) (e0 : Int) (b : Bool) (q0 : q ≠ 0)
    (he : e + P - 1 = -6143) (lt : e0 + ndig c0 - 1 < -6143) (r : Term)
    (hs : «subnormal/3» (dec s0 c0 e0) (boolT b) (.map E) = .ok r) :
    «exponent_limits/5» (dec s q e) (.integer P) (.map E) (dec s0 c0 e0) (boolT b) = .ok r := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ck_struct h,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ck_emax h,
    ck_emin h, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  have hi' : ¬ (6144 : Int) < e + P - 1 := by omega
  have lo' : ¬ e + P - 1 < (-6143 : Int) := by omega
  split
  · rename_i heq; simp at heq; omega
  · simp [hs, lt, he, hi', lo', andAlso_bool]

end DecimalLaws
