module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.AnyCode
public import DecimalLaws.RangeModel
public import DecimalLaws.RangeCtxBase

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`exponent_limits/5`, `overflow_result/2` and `subnormal/3` under a context with
any precision, rounding mode and exponent limits: a zero is held between etiny
and emax (`exlim_zero_r`), a nonzero result above emax overflows to `ovV`, one
below emin, or carried up to it from below, is rounded again at etiny by
`subnormal/3` (`exlim_nz_r`), which rounds there with the context's mode to
`qS` (`subnormal_r`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The exponent a zero is held to. -/
def clampR (P : Nat) (emax emin e : Int) : Int :=
  if emax < e then emax else if e < emin - P + 1 then emin - P + 1 else e

/-- The signals of holding a zero's exponent. -/
def clampSR (P : Nat) (emax emin e : Int) : List String :=
  if emax < e ∨ e < emin - P + 1 then ["clamped"] else []

section limits

variable {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int} {TL : List String} {F : Term}

theorem etiny_r (h : CtxR E P m emax emin TL F) : «etiny/1» (.map E) = .ok (.integer (emin - P + 1)) := by
  simp [«etiny/1», cr_etiny h]

theorem exlim_zero_r (h : CtxR E P m emax emin TL F) (s e : Int) (dg u b : Term) :
    «exponent_limits/5» (dec s 0 e) dg (.map E) u b =
      .ok (.tuple #[dec s 0 (clampR P emax emin e), atoms (clampSR P emax emin e)]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq, Int.natCast_zero]
  simp only [cr_emax_emin h, ne_int_atom, Term.true, Lynx.Except.andAlso_true, cmp_gt, cmp_lt, etiny_r h,
    Lynx.Except.ok_bind, is_map_dec, Lynx.Except.guard_ok, update_exp_dec, Lynx.Except.pure_eq_ok]
  unfold clampR clampSR
  by_cases hi : emax < e
  · simp [hi, boolT, atoms]
  · by_cases lo : e < emin - P + 1
    · simp [hi, lo, boolT, atoms]
    · simp [hi, lo, boolT, atoms]

theorem ovinf_code (m : Mode) (s : Int) :
    «overflow_to_infinity?/2» (.atom m.name) (.integer s) = .ok (boolT (ovInf m s)) := by
  cases m <;> simp [«overflow_to_infinity?/2», Mode.name, ovInf, cmp_eq, boolT]

theorem overflow_r (h : CtxR E P m emax emin TL F) (s c e : Int) :
    «overflow_result/2» (dec s c e) (.map E) = .ok (ovV P m emax s) := by
  simp only [«overflow_result/2», dec_keys_sign, cr_struct_round h, ovinf_code, Lynx.Except.ok_bind,
    isMember_bool, guard_member_bool]
  unfold ovV
  cases ovInf m s
  · simp [cr_prec h, cr_emax h, pow10_nat, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers»,
      Erlang.erlang.«+/2_integers», dec]
  · simp

theorem exlim_nz_r (h : CtxR E P m emax emin TL F)
    (s : Int) (q : Nat) (e : Int) (dg : Int) (s0 : Int) (c0 : Nat) (e0 : Int) (b : Bool) (q0 : q ≠ 0) :
    «exponent_limits/5» (dec s q e) (.integer dg) (.map E) (dec s0 c0 e0) (boolT b) =
      if emax < e + dg - 1 then .ok (.tuple #[ovV P m emax s, atoms ["overflow", "inexact", "rounded"]])
      else if e + dg - 1 < emin ∨ (e + dg - 1 = emin ∧ e0 + ndig c0 - 1 < emin) then
        «subnormal/3» (dec s0 c0 e0) (boolT b) (.map E)
      else .ok (.tuple #[dec s q e, atoms []]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, cr_struct h,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, cr_emax h,
    cr_emin h, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  split
  · rename_i heq; simp at heq; omega
  · by_cases hi : emax < e + dg - 1
    · simp [hi, overflow_r h, atoms]
    · by_cases lo : e + dg - 1 < emin
      · simp [hi, lo]
      · by_cases t1 : e + dg - 1 = emin
        · have hi' : ¬ emax < emin := by omega
          by_cases t2 : e0 + ndig c0 - 1 < emin
          · simp [hi, hi', lo, t1, t2, andAlso_bool]
          · simp [hi, hi', lo, t1, t2, andAlso_bool, boolT, atoms]
        · simp [hi, lo, t1, andAlso_bool, boolT, atoms]

/-- The signals `subnormal/3` gives from the rounded coefficient `q`, whether
the rounding lost anything and the digits it dropped. -/
def subSig (q : Nat) (lost : Bool) (d : Nat) : List String :=
  if q = 0 then ["underflow", "subnormal", "inexact", "rounded", "clamped"]
  else if lost then ["underflow", "subnormal", "inexact", "rounded"]
  else if 0 < d then ["subnormal", "rounded"]
  else ["subnormal"]

theorem subnormal_r (h : CtxR E P m emax emin TL F)
    (s : Int) (c : Nat) (e : Int) (b : Bool) (c0 : c ≠ 0) (hb : b = true → 1 ≤ tdA P emin e) :
    «subnormal/3» (dec s c e) (boolT b) (.map E) =
      .ok (.tuple #[dec s (qS m s c (tdA P emin e) b) (e + tdA P emin e),
        atoms (subSig (qS m s c (tdA P emin e) b) (b || decide (c % 10 ^ tdA P emin e ≠ 0)) (tdA P emin e))]) := by
  rw [«subnormal/3»]
  simp only [dec_keys4, etiny_r h, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», max_int, cmp_eq,
    not_bool, andAlso_bool]
  have et : max (emin - (P : Int) + 1 - e) 0 = (tdA P emin e : Int) := by unfold tdA; omega
  rw [et]
  generalize hd : tdA P emin e = d at hb ⊢
  by_cases d0 : d = 0
  · subst d0
    have bf : b = false := by cases b; rfl; have := hb rfl; omega
    subst bf
    simp [qS_zero, subSig, c0, boolT, atoms, Nat.mod_one]
  have df : (decide ((d : Int) = 0) && !b) = false := by simp; omega
  rw [df]
  have k1 : 1 ≤ d := by omega
  have hl : ∀ g r : Nat, (g = c % 10 ^ d / 10 ^ (d - 1)) → (r = c % 10 ^ (d - 1)) →
      (!decide ((g : Int) = 0) || (b || decide (r ≠ 0))) = (b || decide (c % 10 ^ d ≠ 0)) := by
    intro g r hg hr
    subst hg hr
    have ms := mod_split c d k1
    have z : (((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int) = 0) ↔ c % 10 ^ d / 10 ^ (d - 1) = 0 := by omega
    cases b <;> simp only [z, Bool.false_or, Bool.true_or, Bool.or_true] <;>
      rw [Bool.eq_iff_iff] <;> simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] <;> omega
  have dd : «drop_digits/3» (.integer c) (.integer d) (boolT b) =
      .ok (.tuple #[.integer (c / 10 ^ d : Nat), .integer (c % 10 ^ d / 10 ^ (d - 1) : Nat),
        boolT (b || decide (c % 10 ^ (d - 1) ≠ 0))]) := by
    by_cases big : ndig c < d
    · have lt : c < 10 ^ (d - 1) := Nat.lt_of_lt_of_le (ndig_lt c) (Nat.pow_le_pow_right (by omega) (by omega))
      have e10 : 10 ^ d = 10 ^ (d - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
      have lt2 : c < 10 ^ d := by rw [e10]; omega
      have r1 : c / 10 ^ d = 0 := Nat.div_eq_of_lt lt2
      have r2 : c % 10 ^ d / 10 ^ (d - 1) = 0 := by rw [Nat.mod_eq_of_lt lt2]; exact Nat.div_eq_of_lt lt
      have r3 : (b || decide (c % 10 ^ (d - 1) ≠ 0)) = true := by
        rw [Nat.mod_eq_of_lt lt]; simp [c0]
      rw [r1, r2, r3, «drop_digits/3»]
      have : (ndig c : Int) < d := by omega
      simp [coef_length_nat, cmp_gt, this, boolT]
    · rw [drop_eqA c d (by omega) b, split_eqA c d k1 b]
  simp only [boolT_false, dd, cr_round h, increment_any, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
    guard_member_bool]
  unfold qS
  generalize incC m s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1)) (b || decide (c % 10 ^ (d - 1) ≠ 0)) = inc
  obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, c / 10 ^ d + (if inc = true then 1 else 0) = q1 := ⟨_, rfl⟩
  have sig : (if inc = true then Erlang.erlang.«+/2» (Term.integer ((c / 10 ^ d : Nat) : Int)) (Term.integer 1)
      else Except.ok (Term.integer ((c / 10 ^ d : Nat) : Int))) = Except.ok (Term.integer q1) := by
    rw [← hq1]; cases inc <;> simp
  rw [sig, hq1]
  simp only [Lynx.Except.ok_bind, cmp_eq, cmp_ne, orElse_bool, guard_bool_ne, cmp_gt,
    Erlang.erlang.«+/2_integers», hl _ _ rfl rfl]
  have pos : decide ((0 : Int) < d) = true := by simp; omega
  rw [pos]
  unfold subSig
  by_cases z : q1 = 0
  · simp [z, boolT, atoms]
  · have z' : decide ((q1 : Int) = 0) = false := by simp; omega
    rw [z']
    cases (b || decide (c % 10 ^ d ≠ 0)) <;> simp [z, boolT, atoms, show 0 < d by omega]

end limits

end DecimalLaws
