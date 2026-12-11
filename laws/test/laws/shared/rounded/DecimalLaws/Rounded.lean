module

public import Lynx
public import Elixir.Decimal
public import Elixir.DecimalLaws
public import DecimalLaws.Ctx4
public import DecimalLaws.Pow10
public import DecimalLaws.Representable
public import DecimalLaws.RoundedPure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The default context rounds a finite value as the laws' `rounded/1` does
whenever the rounded value is normal (`ctx4_rounded`): a value of at most 34
digits comes back as is, and a longer one is rounded half up by `precision/5`,
even with a sticky bit, which half up rounding ignores. A carry that lifts a
value just below emin to it goes through `subnormal/3`, which rounds the
unrounded value at etiny to the same decimal.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The decimal of a sign, coefficient and exponent triple. -/
abbrev decR (r : Int × Nat × Int) : Term := dec r.1 r.2.1 r.2.2

theorem test_digits (c : Nat) : Elixir.DecimalLaws.«digits/1» (.integer c) = .ok (.integer (ndig c)) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [Elixir.DecimalLaws.«digits/1».eq_def]
    by_cases h : c < 10
    · have h' : (c : Int) < 10 := by omega
      have nd : ndig c = 1 := by rw [ndig, ite_eq_left_of_eq_true _ _ (eq_true h)]
      simp only [cmp_lt, h', decide_true, boolT_true, Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok, nd]
      rfl
    · have h' : ¬ (c : Int) < 10 := by omega
      have hdiv : (c : Int) / 10 = ((c / 10 : Nat) : Int) := by omega
      simp only [cmp_lt, h', decide_false, boolT_false, Lynx.Except.guard_ok,
        Erlang.erlang.«div/2_nonneg» _ _ (by omega : (0 : Int) ≤ c) (by omega : (10 : Int) ≠ 0), hdiv,
        ih (c / 10) (by omega), Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»]
      have nd : ndig c = ndig (c / 10) + 1 := by rw [ndig, ite_eq_right_of_eq_false _ _ (eq_false h)]
      rw [nd]; simp; omega

theorem rounded_spec (s : Int) (c : Nat) (e : Int) :
    Elixir.DecimalLaws.«rounded/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer (rnd s c e).1, .integer (rnd s c e).2.1, .integer (rnd s c e).2.2]) := by
  rw [Elixir.DecimalLaws.«rounded/1»]
  simp only [test_digits, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», cmp_gt]
  unfold rnd
  by_cases big : 34 < ndig c
  · have big' : (0 : Int) < ndig c - 34 := by omega
    obtain ⟨d, hd⟩ : ∃ d : Nat, (ndig c : Int) - 34 = d := ⟨ndig c - 34, by omega⟩
    have hd' : ndig c - 34 = d := by omega
    rw [hd] at big' ⊢
    have pd := pow_pos10 d
    have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
    simp only [big', decide_true, boolT_true, Lynx.Except.guard_ok, test_pow10, e10, div_nat c (10 ^ d) (by omega),
      rem_nat c (10 ^ d) (by omega), Erlang.erlang.«*/2_integers», cmp_ge, ite_true, big, hd', Lynx.Except.ok_bind]
    unfold rndAt rq
    by_cases up : 10 ^ d ≤ 2 * (c % 10 ^ d)
    · have up' : ((10 ^ d : Nat) : Int) ≤ 2 * ((c % 10 ^ d : Nat) : Int) := by exact_mod_cast up
      simp only [up', up, decide_true, boolT_true, ite_true, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        Erlang.erlang.«+/2_integers», cmp_eq]
      by_cases top : c / 10 ^ d + 1 = 10 ^ 34
      · have top' : ((c / 10 ^ d : Nat) : Int) + 1 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
      · have top' : ¬ ((c / 10 ^ d : Nat) : Int) + 1 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
    · have up' : ¬ ((10 ^ d : Nat) : Int) ≤ 2 * ((c % 10 ^ d : Nat) : Int) := by exact_mod_cast up
      simp only [up', up, decide_false, boolT_false, ite_false, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        Erlang.erlang.«+/2_integers», cmp_eq]
      by_cases top : c / 10 ^ d + 0 = 10 ^ 34
      · have top' : ((c / 10 ^ d : Nat) : Int) + 0 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
      · have top' : ¬ ((c / 10 ^ d : Nat) : Int) + 0 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
  · have big' : ¬ (0 : Int) < ndig c - 34 := by omega
    have big'' : ¬ (34 : Int) < ndig c := by omega
    simp [big', big'', big, boolT, Lynx.Except.guard_ok]

theorem normal_spec {x : Term} (h : Elixir.DecimalLaws.«normal?/1» x = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 ∧
      -6143 ≤ e + ndig c - 1 ∧ x = .tuple #[.integer s, .integer c, .integer e] := by
  unfold Elixir.DecimalLaws.«normal?/1» at h
  split at h
  · simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨hr, hd⟩ := h
    obtain ⟨s, c, e, hs, r1, r2, r3, hx⟩ := representable_spec hr
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp only [test_digits, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
      cmp_ge] at hd
    have hd : -6143 ≤ e + ndig c - 1 := by
      by_cases q : -6143 ≤ e + ndig c - 1
      · exact q
      · simp [q, boolT] at hd
    exact ⟨s, c, e, hs, r1, r2, r3, hd, rfl⟩
  · simp at h

theorem split_digits_eq (c drop : Nat) (hd : 1 ≤ drop) (b : Bool) :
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

theorem do_precision_eq (s : Int) (c d : Nat) (e : Int) (b : Bool) (d1 : 1 ≤ d) :
    ∃ PS : List String, (PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) ∧
      «do_precision/7» (.integer s) (.integer c) (.integer (d + 34 : Nat)) (.integer e) (.integer 34)
        (.atom "half_up") (boolT b) = .ok (.tuple #[decR (rndAt s c d e), atoms PS, .integer 34]) := by
  have sd := split_digits_eq c d d1 b
  have p34 : «pow10/1» (.integer 34) = .ok (.integer (10 ^ 34)) := pow10_nat 34
  rw [«do_precision/7»]
  simp only [min_int, Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind,
    show min ((d + 34 : Nat) : Int) 34 = 34 by omega, show ((d + 34 : Nat) : Int) - 34 = (d : Int) by omega, sd,
    increment_half_up, p34, isMember_bool, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool]
  have gi := guard_iff c d d1
  unfold rndAt rq
  generalize (!decide (((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int) = 0) || (b || decide (c % 10 ^ (d - 1) ≠ 0))) = lost
  have t10 : ((10 : Int) ^ 34) = ((10 ^ 34 : Nat) : Int) := by simp
  have p10 : (10 ^ 34 : Nat) ≠ 0 := by simp
  by_cases inc : 10 ^ d ≤ 2 * (c % 10 ^ d)
  · have inc' : 5 ≤ (((c % 10 ^ d / 10 ^ (d - 1)) : Nat) : Int) := by have := gi.mpr inc; omega
    simp only [inc', inc, decide_true, Bool.not_true, boolT_false, ite_true]
    by_cases top : c / 10 ^ d + 1 = 10 ^ 34
    · have top' : (c : Int) / 10 ^ d + 1 = 10000000000000000000000000000000000 := by
        have : ((c / 10 ^ d + 1 : Nat) : Int) = ((10 ^ 34 : Nat) : Int) := by rw [top]
        simpa using this
      simp only [top, ite_true]
      cases lost
      · exact ⟨["rounded"], Or.inl rfl, by simp [boolT, atoms, dec, decR, top']⟩
      · exact ⟨["inexact", "rounded"], Or.inr rfl, by simp [boolT, atoms, dec, decR, top']⟩
    · have top' : ¬ (c : Int) / 10 ^ d + 1 = 10000000000000000000000000000000000 := by
        intro h; apply top
        have : ((c / 10 ^ d + 1 : Nat) : Int) = ((10 ^ 34 : Nat) : Int) := by simpa using h
        exact_mod_cast this
      simp only [top, ite_false]
      cases lost
      · exact ⟨["rounded"], Or.inl rfl, by simp [boolT, atoms, dec, decR, top']⟩
      · exact ⟨["inexact", "rounded"], Or.inr rfl, by simp [boolT, atoms, dec, decR, top']⟩
  · have inc' : ¬ 5 ≤ (((c % 10 ^ d / 10 ^ (d - 1)) : Nat) : Int) := by
      intro h; exact inc (gi.mp (by omega))
    simp only [inc', inc, decide_false, Bool.not_false, boolT_true, ite_false, Nat.add_zero]
    by_cases top : c / 10 ^ d = 10 ^ 34
    · have top' : (c : Int) / 10 ^ d = 10000000000000000000000000000000000 := by
        have : ((c / 10 ^ d : Nat) : Int) = ((10 ^ 34 : Nat) : Int) := by rw [top]
        simpa using this
      simp only [top, ite_true]
      cases lost
      · exact ⟨["rounded"], Or.inl rfl, by simp [boolT, atoms, dec, decR, top']⟩
      · exact ⟨["inexact", "rounded"], Or.inr rfl, by simp [boolT, atoms, dec, decR, top']⟩
    · have top' : ¬ (c : Int) / 10 ^ d = 10000000000000000000000000000000000 := by
        intro h; apply top
        have : ((c / 10 ^ d : Nat) : Int) = ((10 ^ 34 : Nat) : Int) := by simpa using h
        exact_mod_cast this
      simp only [top, ite_false]
      cases lost
      · exact ⟨["rounded"], Or.inl rfl, by simp [boolT, atoms, dec, decR, top']⟩
      · exact ⟨["inexact", "rounded"], Or.inr rfl, by simp [boolT, atoms, dec, decR, top']⟩

theorem precision_eq (s : Int) (c : Nat) (e : Int) (digits : Term) (hd : DigitsArg c digits (ndig c))
    (b : Bool) (big : 34 < ndig c) :
    ∃ PS : List String, (PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) ∧
      «precision/5» (dec s c e) digits (.integer 34) (.atom "half_up") (boolT b) =
        .ok (.tuple #[decR (rnd s c e), atoms PS, .integer 34]) := by
  rw [«precision/5»]
  simp only [dec_keys_coef, dec_keys4, Lynx.Except.pure_eq_ok]
  rw [precision_digits c digits (ndig c) hd]
  have big' : (34 : Int) < ndig c := by omega
  simp only [Lynx.Except.ok_bind, cmp_gt, big', decide_true, boolT_true]
  obtain ⟨d, hd'⟩ : ∃ d, ndig c = d + 34 := ⟨ndig c - 34, by omega⟩
  obtain ⟨PS, hPS, hp⟩ := do_precision_eq s c d e b (by omega)
  have r : rnd s c e = rndAt s c d e := by
    unfold rnd; rw [ite_t big, hd', Nat.add_sub_cancel]
  rw [hd', r]
  exact ⟨PS, Or.inr hPS, hp⟩

theorem exponent_limits_keep (s : Int) (q : Nat) (e : Int) (F : Term) (s0 : Int) (c0 : Nat) (e0 : Int)
    (b : Bool) (q0 : q ≠ 0) (lo : -6176 ≤ e) (hi : e ≤ 6111)
    (nt : ¬ (e = -6176 ∧ e0 + ndig c0 - 1 < -6143)) :
    «exponent_limits/5» (dec s q e) (.integer 34) (ctxF F) (dec s0 c0 e0) (boolT b) =
      .ok (.tuple #[dec s q e, atoms []]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ctx_keys_struct,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ctx_keys_emax,
    ctx_keys_emin, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  have hi' : ¬ (6144 : Int) < e + 34 - 1 := by omega
  have lo' : ¬ e + 34 - 1 < (-6143 : Int) := by omega
  split
  · rename_i heq; simp at heq; omega
  · by_cases t1 : e + 34 - 1 = (-6143 : Int)
    · have t2 : ¬ e0 + ndig c0 - 1 < (-6143 : Int) := fun h => nt ⟨by omega, h⟩
      simp [hi', lo', t1, t2, boolT, atoms]
    · simp [hi', lo', t1, boolT, atoms]

theorem exponent_limits_tiny (s : Int) (q : Nat) (e : Int) (F : Term) (s0 : Int) (c0 : Nat) (e0 : Int)
    (b : Bool) (q0 : q ≠ 0) (he : e = -6176) (lt : e0 + ndig c0 - 1 < -6143) (r : Term)
    (hs : «subnormal/3» (dec s0 c0 e0) (boolT b) (ctxF F) = .ok r) :
    «exponent_limits/5» (dec s q e) (.integer 34) (ctxF F) (dec s0 c0 e0) (boolT b) = .ok r := by
  subst he
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ctx_keys_struct,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ctx_keys_emax,
    ctx_keys_emin, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  split
  · rename_i heq; simp at heq; omega
  · simp [hs, lt, andAlso_bool]

theorem drop_digits_eq (c k : Nat) (hk : k ≤ ndig c) (b : Bool) :
    «drop_digits/3» (.integer c) (.integer k) (boolT b) = «split_digits/3» (.integer c) (.integer k) (boolT b) := by
  rw [«drop_digits/3»]
  have : ¬ (ndig c : Int) < k := by omega
  simp only [coef_length_nat, Lynx.Except.ok_bind, cmp_gt, this, decide_false, boolT_false]

theorem subnormal_round (s : Int) (c : Nat) (e : Int) (b : Bool) (F : Term) (k : Nat)
    (hk : -6176 - e = k) (k1 : 1 ≤ k) (kn : k ≤ ndig c) :
    ∃ L : List String, okSigs L ∧
      «subnormal/3» (dec s c e) (boolT b) (ctxF F) =
        .ok (.tuple #[dec s (c / 10 ^ k + if 5 ≤ c % 10 ^ k / 10 ^ (k - 1) then 1 else 0 : Nat) (e + k),
          atoms L]) := by
  rw [«subnormal/3»]
  simp only [dec_keys4, etiny_ctx, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», max_int, cmp_eq,
    not_bool, andAlso_bool]
  rw [show max (-6176 - e) 0 = (k : Int) by omega]
  have df : (decide ((k : Int) = 0) && !b) = false := by simp; omega
  rw [df]
  simp only [boolT_false, drop_digits_eq c k kn b, split_digits_eq c k k1 b, ctx_keys_rounding,
    increment_half_up, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, guard_member_bool]
  obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, (c / 10 ^ k + if 5 ≤ c % 10 ^ k / 10 ^ (k - 1) then 1 else 0 : Nat) = q1 :=
    ⟨_, rfl⟩
  rw [hq1]
  have sig : (if decide (5 ≤ ((c % 10 ^ k / 10 ^ (k - 1) : Nat) : Int)) = true then
      Erlang.erlang.«+/2» (Term.integer ((c / 10 ^ k : Nat) : Int)) (Term.integer 1)
      else Except.ok (Term.integer ((c / 10 ^ k : Nat) : Int))) = Except.ok (Term.integer q1) := by
    rw [← hq1]
    by_cases h : 5 ≤ c % 10 ^ k / 10 ^ (k - 1)
    · have h' : 5 ≤ ((c % 10 ^ k / 10 ^ (k - 1) : Nat) : Int) := by omega
      simp only [h, h', decide_true, ite_true, Erlang.erlang.«+/2_integers»]
      push_cast; rfl
    · have h' : ¬ 5 ≤ ((c % 10 ^ k / 10 ^ (k - 1) : Nat) : Int) := by omega
      simp only [h, h', decide_false, ite_false, Nat.add_zero]
      rfl
  rw [sig]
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

theorem rnd_big (s : Int) (c : Nat) (e : Int) (big : 34 < ndig c) :
    (rnd s c e).1 = s ∧ (rnd s c e).2.1 ≠ 0 ∧
      ((rnd s c e).2.2 = e + (ndig c - 34 : Nat) ∨
        (rq c (ndig c - 34) = 10 ^ 34 ∧ rnd s c e = (s, 10 ^ 33, e + (ndig c - 34 : Nat) + 1))) := by
  have pd := pow_pos10 (ndig c - 34)
  have c1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      have : ndig 0 = 1 := by rw [ndig]; simp
      omega
    · exact h
  have lo : 10 ^ 33 ≤ c / 10 ^ (ndig c - 34) := by
    rw [Nat.le_div_iff_mul_le pd, ← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (ndig_le c c1)
  have pos : 0 < rq c (ndig c - 34) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (pow_pos10 33) lo) (Nat.le_add_right _ _)
  unfold rnd rndAt
  rw [ite_t big]
  by_cases top : rq c (ndig c - 34) = 10 ^ 34
  · rw [ite_t top]
    exact ⟨rfl, by simp, Or.inr ⟨top, rfl⟩⟩
  · rw [ite_f top]
    exact ⟨rfl, Nat.ne_of_gt pos, Or.inl rfl⟩

theorem exponent_limits_rnd (s : Int) (c : Nat) (e : Int) (b : Bool) (F : Term) (big : 34 < ndig c)
    (h1 : -6176 ≤ (rnd s c e).2.2) (h2 : (rnd s c e).2.2 ≤ 6111) :
    ∃ ES : List String, okSigs ES ∧
      «exponent_limits/5» (decR (rnd s c e)) (.integer 34) (ctxF F) (dec s c e) (boolT b) =
        .ok (.tuple #[decR (rnd s c e), atoms ES]) := by
  obtain ⟨hs, hc, he⟩ := rnd_big s c e big
  by_cases nt : (rnd s c e).2.2 = -6176 ∧ e + ndig c - 1 < -6143
  · rcases he with he | ⟨top, hr⟩
    · omega
    · have hk : -6176 - e = ((ndig c - 34 + 1 : Nat) : Int) := by rw [hr] at nt; simp at nt; omega
      obtain ⟨L, hL, hsub⟩ := subnormal_round s c e b F (ndig c - 34 + 1) hk (by omega) (by omega)
      have lt : c < 10 ^ (ndig c - 34 + 34) := by rw [Nat.sub_add_cancel (by omega)]; exact ndig_lt c
      obtain ⟨q1, g1⟩ := rq_carry c (ndig c - 34) lt top
      have coef : (c / 10 ^ (ndig c - 34 + 1) +
          if 5 ≤ c % 10 ^ (ndig c - 34 + 1) / 10 ^ (ndig c - 34 + 1 - 1) then 1 else 0) = 10 ^ 33 := by
        rw [Nat.add_sub_cancel, ite_t g1, q1]
        try decide
      rw [coef] at hsub
      have ex : e + ((ndig c - 34 + 1 : Nat) : Int) = -6176 := by omega
      rw [ex] at hsub
      refine ⟨L, hL, ?_⟩
      rw [hr] at nt ⊢
      show «exponent_limits/5» (dec s (10 ^ 33 : Nat) (e + (ndig c - 34 : Nat) + 1)) _ _ _ _ =
        .ok (.tuple #[dec s (10 ^ 33 : Nat) (e + (ndig c - 34 : Nat) + 1), _])
      rw [show e + ((ndig c - 34 : Nat) : Int) + 1 = -6176 by omega]
      exact exponent_limits_tiny s (10 ^ 33) _ F s c e b (by simp) rfl nt.2 _ hsub
  · refine ⟨[], by simp [okSigs], ?_⟩
    have := exponent_limits_keep (rnd s c e).1 (rnd s c e).2.1 (rnd s c e).2.2 F s c e b hc h1 h2 nt
    generalize rnd s c e = r at *
    obtain ⟨r1, r2, r3⟩ := r
    simp only at hs
    subst hs
    exact this

/-- `context/4` without a sticky bit on a nonzero coefficient, down to the branch its fit test picks. -/
theorem ctx4_false_reduce (d : Dispatcher) (s : Int) (c : Nat) (e : Int) (c0 : c ≠ 0) (G : List String) (v : Term)
    (fits : Bool) (hf : fits = (decide ((ndig c : Int) ≤ 34) && !decide (6144 < e + ndig c - 1) &&
      !decide (e + ndig c - 1 < -6143)))
    (h : Writes (match boolT fits with
        | Term.atom "false" => do
          let lynxGenerated12 ← Result.ofExcept
            («precision/5» (dec s (↑c) e) (.integer (ndig c)) (.integer 34) (.atom "half_up") (Term.atom "false"))
          match lynxGenerated12 with
            | Term.tuple { toList := [«_v_result@1», «_v_prec_signals@1», _71] } => do
              let lynxGenerated13 ← Result.ofExcept
                («exponent_limits/5» «_v_result@1» _71 (ctxF (atoms G)) (dec s (↑c) e) (Term.atom "false"))
              match lynxGenerated13 with
                | Term.tuple { toList := [«_v_result@2», «_v_exp_signals@1»] } => do
                  let _v_6 ← Result.ofExcept («merge_signals/3» Term.nil «_v_prec_signals@1» «_v_exp_signals@1»)
                  let lynxGenerated6 ← «handle_error/4» d _v_6 (Term.atom "nil") «_v_result@2» (ctxF (atoms G))
                  match lynxGenerated6 with
                    | Term.tuple { toList := [Term.atom "ok", _v_5] } => Result.ok _v_5
                    | Term.tuple { toList := [Term.atom "error", _v_6] } => do
                      let _10 ← Result.ofExcept (Error.«exception/1» d _v_6)
                      Result.error (Exception.error _10)
                    | _11 => Result.error (Exception.error (Term.tuple #[Term.atom "case_clause", _11]))
                | _5 => Result.error (Exception.error (Term.tuple #[Term.atom "badmatch", _5]))
            | _5 => Result.error (Exception.error (Term.tuple #[Term.atom "badmatch", _5]))
        | Term.atom "true" => Result.ok (dec s (↑c) e)
        | _11 => Result.error (Exception.error (Term.tuple #[Term.atom "case_clause", _11]))) v) :
    Writes («context/4» d (dec s c e) .nil (boolT false) (ctxF (atoms G))) v := by
  have c0' : (c : Int) ≠ 0 := by omega
  have rband (a b : Bool) :
      (Result.ok (boolT a) : Result Term).andAlso (Result.ok (boolT b)) = Result.ok (boolT (a && b)) := by
    cases a <;> cases b <;> rfl
  simp only [«context/4», ctx_keys_struct, «context/5», boolT_false, dec_keys_coef,
    Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
  split
  · rename_i heq; simp at heq; omega
  · simp only [dec_keys3, ctx_keys_struct, Result.guard_eq, Result.tryWith_ok, Term.isMember,
      atom_equalExact, String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false,
      ite_true, coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers»,
      Erlang.erlang.«-/2_integers», ctx_keys_precision, ctx_keys_emax, ctx_keys_emin, Result.pure_eq_ok,
      cmp_le, above_emax_int, below_emin_int, not_bool, ctx_keys_rounding, rband, ← hf]
    exact h

/-- The default context returns `rounded/1` of a nonzero value whose rounded exponent is within the
representable range, for a sticky bit only after more than 34 digits. -/
theorem ctx4_rounded (d : Dispatcher) (s : Int) (c : Nat) (e : Int) (b : Bool) (c0 : c ≠ 0)
    (hb : b = true → 35 ≤ ndig c) (h1 : -6176 ≤ (rnd s c e).2.2) (h2 : (rnd s c e).2.2 ≤ 6111)
    (G : List String) :
    Writes («context/4» d (dec s c e) .nil (boolT b) (ctxF (atoms G))) (decR (rnd s c e)) := by
  by_cases big : 34 < ndig c
  · obtain ⟨ES, hES, hx⟩ := exponent_limits_rnd s c e b .nil big h1 h2
    cases b
    · obtain ⟨PS, hPS, hp⟩ := precision_eq s c e (.integer (ndig c)) (Or.inr ⟨rfl, rfl⟩) false big
      obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES hPS hES
      refine ctx4_false_reduce d s c e c0 G _ false (by
        have : ¬ (ndig c : Int) ≤ 34 := by omega
        simp [this]) ?_
      simp only [boolT_false] at hp hx
      simp only [hp, ofExcept_ok_bind, exponent_limits_flags, hx, hm]
      exact handle_error_finish d S G hS _ _ rfl
    · obtain ⟨PS, hPS, hp⟩ := precision_eq s c e (.atom "nil") (Or.inl ⟨rfl, rfl⟩) true big
      obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES hPS hES
      simp only [boolT_true] at hp hx
      simp only [«context/4», ctx_keys_struct, «context/5», boolT_true, ctx_keys_precision, ctx_keys_rounding,
        Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, exponent_limits_flags, hx, hm]
      exact handle_error_finish d S G hS _ _ rfl
  · have bf : b = false := by cases b; rfl; have := hb rfl; omega
    subst bf
    have r : rnd s c e = (s, c, e) := by unfold rnd; rw [ite_f big]
    rw [r] at h1 h2 ⊢
    obtain ⟨v, hv, hw⟩ := ctx4_writes d s c e false
    have lt : c < 10 ^ 34 := (lt_pow_iff c 34 (by omega)).mpr (by omega)
    rw [hv rfl c0 lt h1 h2] at hw
    exact hw G

/-- `ctx4_writes` with one value for every dispatcher. -/
theorem ctx4_writes_all (s : Int) (c : Nat) (e : Int) (b : Bool) :
    ∃ v : Term, ∀ (d : Dispatcher) (G : List String),
      Writes («context/4» d (dec s c e) .nil (boolT b) (ctxF (atoms G))) v := by
  cases b
  · by_cases c0 : c = 0
    · subst c0
      obtain ⟨R, ES, hES, hx, -⟩ := exponent_limits_ok s 0 e 1 .nil s 0 e false
      obtain ⟨S, hS, hm⟩ := merge_signals_ok [] ES (Or.inl rfl) hES
      refine ⟨R, fun d G => ?_⟩
      simp only [boolT_false, Int.natCast_zero, Int.natCast_one] at hx hm
      simp only [«context/4», ctx_keys_struct, «context/5», boolT_false, Int.natCast_zero, dec_keys_coef,
        Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const,
        exponent_limits_flags, hx, ofExcept_ok_bind, atoms_nil]
      simp only [atoms_nil] at hm
      simp only [hm, ofExcept_ok_bind]
      exact handle_error_finish d S G hS R _ rfl
    · by_cases fits : (ndig c : Int) ≤ 34 ∧ ¬ (6144 < e + ndig c - 1) ∧ ¬ (e + ndig c - 1 < -6143)
      · refine ⟨dec s c e, fun d G => ctx4_false_reduce d s c e c0 G _ true (by simp [fits]) ?_⟩
        exact writes_ok _
      · obtain ⟨q, e', PS, dg, hq, hPS, hp, -⟩ :=
          precision_ok s c e (.integer (ndig c)) (ndig c) (Or.inr ⟨rfl, rfl⟩) false
        obtain ⟨qn, rfl⟩ := Int.eq_ofNat_of_zero_le hq
        obtain ⟨R, ES, hES, hx, -⟩ := exponent_limits_ok s qn e' dg .nil s c e false
        obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES hPS hES
        refine ⟨R, fun d G => ctx4_false_reduce d s c e c0 G _ false (by
          by_cases h1 : (ndig c : Int) ≤ 34 <;> by_cases h2 : (6144 : Int) < e + ndig c - 1 <;>
            by_cases h3 : e + ndig c - 1 < (-6143 : Int) <;> simp [h1, h2, h3] <;> omega) ?_⟩
        simp only [boolT_false] at hp hx
        simp only [hp, ofExcept_ok_bind, exponent_limits_flags, hx, hm]
        exact handle_error_finish d S G hS R _ rfl
  · obtain ⟨q, e', PS, dg, hq, hPS, hp, -⟩ := precision_ok s c e (.atom "nil") (ndig c) (Or.inl ⟨rfl, rfl⟩) true
    obtain ⟨qn, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain ⟨R, ES, hES, hx, -⟩ := exponent_limits_ok s qn e' dg .nil s c e true
    obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES hPS hES
    refine ⟨R, fun d G => ?_⟩
    simp only [boolT_true] at hp hx
    simp only [«context/4», ctx_keys_struct, «context/5», boolT_true, ctx_keys_precision, ctx_keys_rounding,
      Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, exponent_limits_flags, hx, hm]
    exact handle_error_finish d S G hS R _ rfl

end DecimalLaws
