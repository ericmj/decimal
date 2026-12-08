module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

namespace DecimalLaws
open Elixir.Decimal

/-- An Erlang boolean. -/
def boolT (b : Bool) : Term := if b then Term.true else Term.false

@[simp] theorem boolT_true : boolT true = .atom "true" := id rfl
@[simp] theorem boolT_false : boolT false = .atom "false" := id rfl

theorem div_nat (x y : Nat) (h : y ≠ 0) :
    Erlang.erlang.«div/2» (.integer x) (.integer y) = .ok (.integer ((x / y : Nat) : Int)) := by
  rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by omega)]
  simp

theorem rem_nat (x y : Nat) (h : y ≠ 0) :
    Erlang.erlang.«rem/2» (.integer x) (.integer y) = .ok (.integer ((x % y : Nat) : Int)) := by
  rw [Erlang.erlang.«rem/2_nonneg» _ _ (by omega) (by omega)]
  simp

theorem split_digits_ok (c : Nat) (drop : Int) (hd : 0 ≤ drop) (b : Bool) :
    ∃ q g : Nat, ∃ r : Bool,
      «split_digits/3» (.integer c) (.integer drop) (boolT b) = .ok (.tuple #[.integer q, .integer g, boolT r]) := by
  rw [«split_digits/3».eq_def]
  split
  · exact ⟨c, 0, b, rfl⟩
  · refine ⟨c / 10, c % 10, b, ?_⟩
    simp [div_nat, rem_nat]
  · rename_i h0 h1
    have h0' : drop ≠ 0 := fun h => h0 (by rw [h])
    have h1' : drop ≠ 1 := fun h => h1 (by rw [h])
    obtain ⟨m, hm⟩ : ∃ m : Nat, drop - 1 = m := ⟨(drop - 1).toNat, by omega⟩
    have p := pow10_nat m
    simp only [Erlang.erlang.«-/2_integers», hm, p, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers»]
    have pos : 0 < 10 ^ m := Nat.pos_of_ne_zero (by simp)
    have e1 : ((10:Int) ^ m * 10) = ((10 ^ m * 10 : Nat) : Int) := by simp
    have e2 : ((10:Int) ^ m) = ((10 ^ m : Nat) : Int) := by simp
    rw [e1, div_nat _ _ (by omega), rem_nat _ _ (by omega), e2]
    simp only [Lynx.Except.ok_bind, div_nat _ _ (by omega : 10 ^ m ≠ 0), rem_nat _ _ (by omega : 10 ^ m ≠ 0)]
    cases b
    · by_cases z : c % (10 ^ m * 10) % 10 ^ m = 0
      · refine ⟨c / (10 ^ m * 10), c % (10 ^ m * 10) / 10 ^ m, false, ?_⟩
        simp [z]
      · refine ⟨c / (10 ^ m * 10), c % (10 ^ m * 10) / 10 ^ m, true, ?_⟩
        simp [z]
        have mm : c % (10 ^ m * 10) % 10 ^ m = c % 10 ^ m := Nat.mod_mul_right_mod _ _ _
        intro h; apply z; rw [mm]; exact_mod_cast h
    · refine ⟨c / (10 ^ m * 10), c % (10 ^ m * 10) / 10 ^ m, true, ?_⟩
      simp

theorem min_int (a b : Int) : Erlang.erlang.«min/2» (.integer a) (.integer b) = .ok (.integer (min a b)) := by
  simp only [Erlang.erlang.«min/2», Term.compare_integers, Except.ok.injEq]
  split <;> rename_i h <;> rw [Ordering.isLE_iff_ne_gt, Int.compare_eq_gt] at h <;> congr 1 <;> omega

theorem max_int (a b : Int) : Erlang.erlang.«max/2» (.integer a) (.integer b) = .ok (.integer (max a b)) := by
  simp only [Erlang.erlang.«max/2», Term.compare_integers, Except.ok.injEq]
  split <;> rename_i h <;> rw [Ordering.isGE_iff_ne_lt, Int.compare_eq_lt] at h <;> congr 1 <;> omega

theorem cmp_lt (x y : Int) : Erlang.erlang.«</2» (.integer x) (.integer y) = .ok (boolT (decide (x < y))) := by
  by_cases h : x < y <;> simp [h, boolT]
theorem cmp_le (x y : Int) : Erlang.erlang.«=</2» (.integer x) (.integer y) = .ok (boolT (decide (x ≤ y))) := by
  by_cases h : x ≤ y <;> simp [h, boolT]
theorem cmp_gt (x y : Int) : Erlang.erlang.«>/2» (.integer x) (.integer y) = .ok (boolT (decide (y < x))) := by
  by_cases h : y < x <;> simp [h, boolT]
theorem cmp_ge (x y : Int) : Erlang.erlang.«>=/2» (.integer x) (.integer y) = .ok (boolT (decide (y ≤ x))) := by
  by_cases h : y ≤ x <;> simp [h, boolT]
theorem cmp_eq (x y : Int) : Erlang.erlang.«==/2» (.integer x) (.integer y) = .ok (boolT (decide (x = y))) := by
  by_cases h : x = y <;> simp [h, boolT]
theorem cmp_ne (x y : Int) : Erlang.erlang.«/=/2» (.integer x) (.integer y) = .ok (boolT (!decide (x = y))) := by
  by_cases h : x = y <;> simp [h, boolT]

theorem ne_atoms (a b : String) :
    Erlang.erlang.«/=/2» (.atom a) (.atom b) = .ok (boolT (!decide (a = b))) := by
  by_cases h : a = b
  · subst h; simp [Erlang.erlang.«/=/2», boolT, Term.equal_eq_decide]
  · simp [Erlang.erlang.«/=/2», boolT, Term.equal_eq_decide, h]

theorem eq_atoms (a b : String) :
    Erlang.erlang.«==/2» (.atom a) (.atom b) = .ok (boolT (decide (a = b))) := by
  by_cases h : a = b
  · subst h; simp [boolT]
  · simp [Erlang.erlang.«==/2», boolT, Term.equal_eq_decide, h]

theorem increment_half_up (s q g : Int) (r : Term) :
    «increment?/5» (.atom "half_up") (.integer s) (.integer q) (.integer g) r =
      .ok (boolT (decide (5 ≤ g))) := by
  rw [«increment?/5», cmp_ge]

theorem isMember_bool (b : Bool) : (boolT b).isMember [Term.atom "false", Term.atom "nil"] = boolT (!b) := by
  cases b <;> simp [Term.isMember, atom_equalExact]

theorem orElse_bool (a b : Bool) :
    Lynx.Except.orElse (.ok (boolT a)) (.ok (boolT b)) = .ok (boolT (a || b)) := by
  cases a <;> cases b <;> rfl

theorem do_precision_ok (s : Int) (c nd P : Nat) (e : Int) (b : Bool) (hP : P ≤ nd) :
    ∃ q e' : Int, ∃ PS : List String, 0 ≤ q ∧ (PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) ∧
      «do_precision/7» (.integer s) (.integer c) (.integer nd) (.integer e) (.integer P)
        (.atom "half_up") (boolT b) = .ok (.tuple #[dec s q e', atoms PS, .integer P]) := by
  obtain ⟨q, g, r, sd⟩ := split_digits_ok c ((nd : Int) - P) (by omega) b
  rw [«do_precision/7»]
  simp only [min_int, Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind,
    show min (nd : Int) P = P by omega, sd, increment_half_up, pow10_nat, isMember_bool, cmp_ne,
    Lynx.Except.pure_eq_ok, orElse_bool]
  generalize decide (5 ≤ (g:Int)) = inc
  generalize (!decide ((g:Int) = 0) || r) = lost
  obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, (if inc then (q + 1 : Int) else q) = q1 :=
    ⟨if inc then q + 1 else q, by cases inc <;> simp⟩
  have sig : Lynx.Except.guard (Except.ok (boolT (!inc)))
      (fun _ => Except.ok (Term.integer ↑q)) (fun _ => Erlang.erlang.«+/2» (Term.integer ↑q) (Term.integer 1)) =
      Except.ok (Term.integer q1) := by
    rw [← hq1]; cases inc <;> rfl
  rw [sig]
  simp only [Lynx.Except.ok_bind, cmp_eq]
  have hd : ((10:Int) ^ P) = ((10 ^ P : Nat) : Int) := by simp
  rw [hd]
  generalize decide ((q1:Int) = ((10 ^ P : Nat) : Int)) = top
  cases lost <;> cases top
  · refine ⟨q1, e + (nd - P), ["rounded"], by omega, Or.inl rfl, ?_⟩
    simp [boolT, dec, atoms, Lynx.Except.guard_ok]
  · refine ⟨(q1 / 10 : Nat), e + (nd - P) + 1, ["rounded"], by omega, Or.inl rfl, ?_⟩
    simp [boolT, dec, atoms, Lynx.Except.guard_ok, div_nat]
  · refine ⟨q1, e + (nd - P), ["inexact", "rounded"], by omega, Or.inr rfl, ?_⟩
    simp [boolT, dec, atoms, Lynx.Except.guard_ok]
  · refine ⟨(q1 / 10 : Nat), e + (nd - P) + 1, ["inexact", "rounded"], by omega, Or.inr rfl, ?_⟩
    simp [boolT, dec, atoms, Lynx.Except.guard_ok, div_nat]

/-- The digit count `precision/5` works with: counted, or given by the caller. -/
def DigitsArg (c : Nat) (digits : Term) (nd : Nat) : Prop :=
  (digits = .atom "nil" ∧ nd = ndig c) ∨ (digits = .integer nd ∧ nd = ndig c)

theorem precision_digits (c : Nat) (digits : Term) (nd : Nat) (h : DigitsArg c digits nd) :
    (Lynx.Except.guard (Except.ok (digits.isMember [Term.atom "false", Term.atom "nil"]))
      (fun _ => «coef_length/1» (.integer c)) (fun _ => Except.ok digits)) = .ok (.integer nd) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [Term.isMember, atom_equalExact, coef_length_nat, Lynx.Except.guard_ok]
  · simp only [Term.isMember, Term.equalExact_eq_decide, Term.fuel]
    simp [Term.compareExact, Term.Compare.compareStep, Lynx.Except.guard_ok]

theorem precision_ok (s : Int) (c : Nat) (e : Int) (digits : Term) (nd : Nat) (hd : DigitsArg c digits nd)
    (b : Bool) :
    ∃ q e' : Int, ∃ PS : List String, ∃ dg : Nat, 0 ≤ q ∧
      (PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) ∧
      «precision/5» (dec s c e) digits (.integer 34) (.atom "half_up") (boolT b) =
        .ok (.tuple #[dec s q e', atoms PS, .integer dg]) ∧
      (nd ≤ 34 → b = false → q = c ∧ e' = e ∧ PS = [] ∧ dg = nd) := by
  rw [«precision/5»]
  simp only [dec_keys_coef, dec_keys4, Lynx.Except.pure_eq_ok]
  rw [precision_digits c digits nd hd]
  simp only [Lynx.Except.ok_bind, cmp_gt]
  by_cases big : (34 : Int) < nd
  · simp only [big, decide_true, boolT_true]
    obtain ⟨q, e', PS, hq, hPS, hp⟩ := do_precision_ok s c nd 34 e b (by omega)
    refine ⟨q, e', PS, 34, hq, Or.inr hPS, ?_, fun h => by omega⟩
    exact hp
  · simp only [big, decide_false, boolT_false]
    cases b
    · refine ⟨c, e, [], nd, by omega, Or.inl rfl, ?_, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      simp [boolT, Lynx.Except.guard_ok, atom_equalExact]
      rfl
    · obtain ⟨q, e', PS, hq, hPS, hp⟩ := do_precision_ok s c nd nd e true (by omega)
      refine ⟨q, e', PS, nd, hq, Or.inr hPS, ?_, fun _ h => by cases h⟩
      simp [Lynx.Except.guard_ok, ne_atoms]
      exact hp

theorem etiny_ctx (F : Term) : «etiny/1» (ctxF F) = .ok (.integer (-6176)) := by
  simp [«etiny/1», ctx_keys_etiny]

theorem drop_digits_ok (c : Nat) (drop : Int) (hd : 0 ≤ drop) (b : Bool) :
    ∃ q g : Nat, ∃ r : Bool,
      «drop_digits/3» (.integer c) (.integer drop) (boolT b) = .ok (.tuple #[.integer q, .integer g, boolT r]) := by
  rw [«drop_digits/3»]
  simp only [coef_length_nat, Lynx.Except.ok_bind, cmp_gt]
  by_cases big : (ndig c : Int) < drop
  · refine ⟨0, 0, true, ?_⟩
    simp [big]
  · simp only [big, decide_false, boolT_false]
    exact split_digits_ok c drop hd b

theorem dec_keys_sign (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "sign"] (dec s c e) = [.atom "Elixir.Decimal", .integer s] := id rfl

theorem ctx_keys_struct_rounding (F : Term) :
    Term.getMapKeys [.atom "__struct__", .atom "rounding"] (ctxF F) =
      [.atom "Elixir.Decimal.Context", .atom "half_up"] := id rfl

theorem overflow_result_ok (s c e : Int) (F : Term) : ∃ R, «overflow_result/2» (dec s c e) (ctxF F) = .ok R := by
  simp [«overflow_result/2», dec_keys_sign, ctx_keys_struct_rounding, «overflow_to_infinity?/2»,
    Lynx.Except.guard_ok, Term.isMember, atom_equalExact]

def okSigs (L : List String) : Prop := ∀ a ∈ L, okSig a

theorem andAlso_bool (a b : Bool) :
    Lynx.Except.andAlso (.ok (boolT a)) (.ok (boolT b)) = .ok (boolT (a && b)) := by
  cases a <;> cases b <;> rfl

theorem guard_bool_ne (y : Bool) (A B : Unit → Except Exception α) :
    Lynx.Except.guard (Lynx.Except.andAlso (Erlang.erlang.«/=/2» (boolT y) (.atom "nil"))
      (Erlang.erlang.«/=/2» (boolT y) (.atom "false"))) A B = if y then A () else B () := by
  cases y <;> simp [boolT, ne_atoms, Lynx.Except.guard_ok]

theorem guard_member_bool (y : Bool) (A B : Unit → Except Exception α) :
    Lynx.Except.guard (.ok ((boolT y).isMember [Term.atom "false", Term.atom "nil"])) A B =
      if y then B () else A () := by
  cases y <;> simp [isMember_bool, Lynx.Except.guard_ok, boolT]

theorem not_bool (b : Bool) : Erlang.erlang.«not/1» (boolT b) = .ok (boolT (!b)) := by
  cases b <;> rfl

theorem subnormal_ok (s : Int) (c : Nat) (e : Int) (b : Bool) (F : Term) :
    ∃ R : Term, ∃ L : List String, okSigs L ∧
      «subnormal/3» (dec s c e) (boolT b) (ctxF F) = .ok (.tuple #[R, atoms L]) ∧
      (-6176 ≤ e → b = false → R = dec s c e ∧ L = ["subnormal"]) := by
  rw [«subnormal/3»]
  simp only [dec_keys4, etiny_ctx, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», max_int, cmp_eq,
    not_bool, andAlso_bool]
  obtain ⟨dn, hdn⟩ : ∃ dn : Nat, max (-6176 - e) 0 = dn := ⟨(max (-6176 - e) 0).toNat, by omega⟩
  rw [hdn]
  by_cases direct : (decide ((dn : Int) = 0) && !b) = true
  · rw [direct]
    refine ⟨dec s c e, ["subnormal"], by simp [okSigs, okSig], ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    simp [boolT]
  · have df : (decide ((dn : Int) = 0) && !b) = false := by simpa using direct
    rw [df]
    obtain ⟨q, g, r, dd⟩ := drop_digits_ok c dn (by omega) b
    simp only [boolT_false, dd, ctx_keys_rounding, increment_half_up, Lynx.Except.pure_eq_ok,
      Lynx.Except.ok_bind, guard_member_bool]
    obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, (if decide (5 ≤ (g:Int)) = true then (q + 1 : Int) else q) = q1 :=
      ⟨if 5 ≤ g then q + 1 else q, by by_cases h : 5 ≤ g <;> simp [h] <;> omega⟩
    have sig : (if decide (5 ≤ (g:Int)) = true then Erlang.erlang.«+/2» (Term.integer ↑q) (Term.integer 1)
        else Except.ok (Term.integer ↑q)) = Except.ok (Term.integer q1) := by
      rw [← hq1]; split <;> simp
    rw [sig]
    have vac : -6176 ≤ e → b = false → False := by
      intro he hb; subst hb; simp at df; omega
    simp only [Lynx.Except.ok_bind, cmp_eq, cmp_ne, orElse_bool, guard_bool_ne, cmp_gt,
      Erlang.erlang.«+/2_integers»]
    generalize decide ((q1 : Int) = 0) = z
    generalize (!decide ((g : Int) = 0) || r) = lost
    generalize decide ((0 : Int) < dn) = pos
    cases z <;> cases lost <;> cases pos
    · refine ⟨dec s q1 (e + dn), ["subnormal"], by simp [okSigs, okSig], ?_, fun he hb => (vac he hb).elim⟩
      simp [dec, atoms, boolT]
    · refine ⟨dec s q1 (e + dn), ["subnormal", "rounded"], by simp [okSigs, okSig], ?_, fun he hb => (vac he hb).elim⟩
      simp [dec, atoms, boolT]
    · refine ⟨dec s q1 (e + dn), ["underflow", "subnormal", "inexact", "rounded"], by simp [okSigs, okSig], ?_, fun he hb => (vac he hb).elim⟩
      simp [dec, atoms, boolT]
    · refine ⟨dec s q1 (e + dn), ["underflow", "subnormal", "inexact", "rounded"], by simp [okSigs, okSig], ?_, fun he hb => (vac he hb).elim⟩
      simp [dec, atoms, boolT]
    · refine ⟨dec s q1 (e + dn), ["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig], ?_, fun he hb => (vac he hb).elim⟩
      simp [dec, atoms, boolT]
    · refine ⟨dec s q1 (e + dn), ["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig], ?_, fun he hb => (vac he hb).elim⟩
      simp [dec, atoms, boolT]
    · refine ⟨dec s q1 (e + dn), ["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig], ?_, fun he hb => (vac he hb).elim⟩
      simp [dec, atoms, boolT]
    · refine ⟨dec s q1 (e + dn), ["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig], ?_, fun he hb => (vac he hb).elim⟩
      simp [dec, atoms, boolT]

theorem dec_keys3 (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "exp"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer e] := id rfl

theorem dec_keys_struct_exp (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "exp"] (dec s c e) = [.atom "Elixir.Decimal", .integer e] := id rfl

theorem ctx_keys_emax_emin (F : Term) :
    Term.getMapKeys [.atom "__struct__", .atom "emax", .atom "emin"] (ctxF F) =
      [.atom "Elixir.Decimal.Context", .integer 6144, .integer (-6143)] := id rfl

theorem is_map_dec (s c e : Int) : Erlang.erlang.«is_map/1» (dec s c e) = .ok Term.true := id rfl

theorem update_exp_dec (s c e e' : Int) :
    Erlang.maps.«update/3» (.atom "exp") (.integer e') (dec s c e) = .ok (dec s c e') := by
  simp [Erlang.maps.«update/3», Term.mapPut, dec]

theorem ne_int_atom (n : Int) (a : String) :
    Erlang.erlang.«/=/2» (.integer n) (.atom a) = .ok Term.true := by
  simp only [Erlang.erlang.«/=/2», Term.equal_eq_decide, Term.fuel]
  simp [Term.compare, Term.Compare.compareStep]

theorem isMember_int_special (n : Int) :
    (Term.integer n).isMember [Term.atom "NaN", Term.atom "inf"] = .atom "false" := by
  simp only [Term.isMember, Term.equalExact_eq_decide, Term.fuel]
  simp [Term.compareExact, Term.Compare.compareStep]

theorem above_emax_int (a m : Int) : «above_emax?/2» (.integer a) (.integer m) = .ok (boolT (decide (m < a))) := by
  unfold «above_emax?/2»; exact cmp_gt a m

theorem below_emin_int (a m : Int) : «below_emin?/2» (.integer a) (.integer m) = .ok (boolT (decide (a < m))) := by
  unfold «below_emin?/2»; exact cmp_lt a m

theorem exponent_limits_ok (s : Int) (q : Nat) (e : Int) (dg : Nat) (F : Term) (s0 : Int) (c0 : Nat)
    (e0 : Int) (b : Bool) :
    ∃ R : Term, ∃ L : List String, okSigs L ∧
      «exponent_limits/5» (dec s q e) (.integer dg) (ctxF F) (dec s0 c0 e0) (boolT b) =
        .ok (.tuple #[R, atoms L]) ∧
      (q ≠ 0 → s0 = s → c0 = q → e0 = e → dg = ndig q → -6176 ≤ e → e + dg - 1 ≤ 6144 → b = false →
        R = dec s q e) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  by_cases q0 : q = 0
  · subst q0
    simp only [Int.natCast_zero, ctx_keys_emax_emin, ne_int_atom, Term.true, Lynx.Except.andAlso_true,
      cmp_gt, cmp_lt, etiny_ctx, Lynx.Except.ok_bind, is_map_dec, Lynx.Except.guard_ok, update_exp_dec,
      Lynx.Except.pure_eq_ok]
    generalize decide ((6144 : Int) < e) = hi
    generalize decide (e < (-6176 : Int)) = lo
    cases hi <;> cases lo
    · exact ⟨dec s 0 e, [], by simp [okSigs], by simp [boolT, atoms], fun h => absurd rfl h⟩
    · exact ⟨dec s 0 (-6176), ["clamped"], by simp [okSigs, okSig], by simp [boolT, atoms],
        fun h => absurd rfl h⟩
    · exact ⟨dec s 0 6144, ["clamped"], by simp [okSigs, okSig], by simp [boolT, atoms],
        fun h => absurd rfl h⟩
    · exact ⟨dec s 0 6144, ["clamped"], by simp [okSigs, okSig], by simp [boolT, atoms],
        fun h => absurd rfl h⟩
  · have q0' : (q : Int) ≠ 0 := by omega
    simp only [dec_keys_struct_exp, ctx_keys_struct,
      Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ctx_keys_emax,
      ctx_keys_emin, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
      coef_length_nat, cmp_lt]
    by_cases hi : (6144 : Int) < e + dg - 1
    · obtain ⟨R, hR⟩ := overflow_result_ok s q e F
      refine ⟨R, ["overflow", "inexact", "rounded"], by simp [okSigs, okSig], ?_, fun _ _ _ _ _ _ h => by omega⟩
      split
      · rename_i heq; simp at heq; omega
      · simp [hi, hR, atoms]
    by_cases lo : e + dg - 1 < (-6143 : Int)
    · obtain ⟨R, L, hL, hs, ex⟩ := subnormal_ok s0 c0 e0 b F
      refine ⟨R, L, hL, ?_, ?_⟩
      · split
        · rename_i heq; simp at heq; omega
        · simp [hi, lo, hs]
      · intro _ h1 h2 h3 _ h5 _ h7
        subst h1 h2 h3
        exact (ex h5 h7).1
    by_cases tiny : e + dg - 1 = (-6143 : Int) ∧ e0 + ndig c0 - 1 < (-6143 : Int)
    · obtain ⟨R, L, hL, hs, ex⟩ := subnormal_ok s0 c0 e0 b F
      refine ⟨R, L, hL, ?_, ?_⟩
      · split
        · rename_i heq; simp at heq; omega
        · simp [hi, lo, hs, tiny.1, tiny.2, andAlso_bool]
      · intro _ h1 h2 h3 h4 _ _ _
        subst h1 h2 h3 h4
        omega
    · refine ⟨dec s q e, [], by simp [okSigs], ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
      split
      · rename_i heq; simp at heq; omega
      · by_cases t1 : e + dg - 1 = (-6143 : Int)
        · have t2 : ¬ e0 + ndig c0 - 1 < (-6143 : Int) := fun h => tiny ⟨t1, h⟩
          simp [hi, lo, t1, t2, boolT, atoms]
        · simp [hi, lo, t1, boolT, atoms]

theorem put_uniq_atoms (A L : List String) :
    «put_uniq/2» (atoms A) (atoms L) = .ok (atoms (recF L A)) := by
  induction L generalizing A with
  | nil => simp [«put_uniq/2», recF]
  | cons a L ih =>
    rw [atoms_cons, «put_uniq/2»]
    have one : «put_uniq/2» (atoms A) (.atom a) =
        .ok (atoms (if a ∈ A then A else a :: A)) := by
      rw [«put_uniq/2»]
      · simp only [member_atoms]
        by_cases h : a ∈ A <;> simp [h]
      all_goals (intros; contradiction)
    simp only [one, Lynx.Except.ok_bind, ih, recF]

theorem recF_ok (L A : List String) (hL : okSigs L) (hA : okSigs A) : okSigs (recF L A) := by
  induction L generalizing A with
  | nil => exact hA
  | cons a L ih =>
    refine ih _ (fun b hb => hL b (by simp [hb])) ?_
    intro b hb
    split at hb
    · exact hA b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hL b (by simp)
      · exact hA b hb

theorem eq_cons_nil (a b : Term) : Erlang.erlang.«==/2» (.cons a b) .nil = .ok Term.false := by
  simp only [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.fuel]
  simp [Term.compare, Term.Compare.compareStep]

theorem merge_signals_ok (PS ES : List String) (hPS : PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"])
    (hES : okSigs ES) :
    ∃ S, okSigs S ∧ «merge_signals/3» Term.nil (atoms PS) (atoms ES) = .ok (atoms S) := by
  cases ES with
  | nil =>
    rcases hPS with rfl | rfl | rfl
    · exact ⟨[], by simp [okSigs], by simp [«merge_signals/3»]⟩
    · refine ⟨["rounded"], by simp [okSigs, okSig], ?_⟩
      simp [«merge_signals/3», Lynx.Except.guard_ok, eq_cons_nil, Erlang.lists.«reverse/1», atoms]
    · refine ⟨["rounded", "inexact"], by simp [okSigs, okSig], ?_⟩
      simp [«merge_signals/3», Lynx.Except.guard_ok, eq_cons_nil, Erlang.lists.«reverse/1», atoms]
  | cons a ES =>
    have hp : okSigs PS := by rcases hPS with rfl | rfl | rfl <;> simp [okSigs, okSig]
    refine ⟨recF (a :: ES) (recF PS []), recF_ok _ _ hES (recF_ok _ _ hp (by simp [okSigs])), ?_⟩
    rw [atoms_cons, «merge_signals/3»]
    · simp only [reduceCtorEq, imp_self, forall_const, Lynx.Except.ok_bind]
      rw [show (Term.nil : Term) = atoms [] from rfl, put_uniq_atoms, Lynx.Except.ok_bind,
        ← atoms_cons, put_uniq_atoms]
    all_goals (intro _ h; cases h)

theorem ctx_keys_rounding2 (F : Term) :
    Term.getMapKeys [.atom "__struct__", .atom "rounding"] (ctxF F) =
      [.atom "Elixir.Decimal.Context", .atom "half_up"] := id rfl

theorem overflow_result_flags (n F : Term) :
    «overflow_result/2» n (ctxF F) = «overflow_result/2» n (ctxF .nil) := by
  simp only [«overflow_result/2», ctx_keys_rounding2, ctx_keys_precision, ctx_keys_emax]

theorem subnormal_flags (n b F : Term) :
    «subnormal/3» n b (ctxF F) = «subnormal/3» n b (ctxF .nil) := by
  simp only [«subnormal/3», etiny_ctx, ctx_keys_rounding]

theorem exponent_limits_flags (r dg u b F : Term) :
    «exponent_limits/5» r dg (ctxF F) u b = «exponent_limits/5» r dg (ctxF .nil) u b := by
  simp only [«exponent_limits/5», ctx_keys_emax_emin, etiny_ctx, ctx_keys_struct, ctx_keys_emax,
    ctx_keys_emin, subnormal_flags, overflow_result_flags]

end DecimalLaws
