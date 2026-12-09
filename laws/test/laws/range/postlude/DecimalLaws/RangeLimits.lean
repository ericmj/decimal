module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.AnyCtx4
public import DecimalLaws.Ctx5
public import DecimalLaws.RangeModel
public import DecimalLaws.RangeCtxBase

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`exponent_limits/5` and `subnormal/3` under the default precision and rounding
with any flags, for every exponent: a zero is held between etiny and emax
(`exlim_zero`), a nonzero result above emax overflows to Infinity, one below
emin, or carried up to it from below, is rounded again at etiny by
`subnormal/3` (`exlim_nz`), which rounds half up there (`subnormal_rq`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The exponent a zero is held to. -/
def clampE (e : Int) : Int := if 6144 < e then 6144 else if e < -6176 then -6176 else e

/-- The signals of holding a zero's exponent. -/
def clampS (e : Int) : List String := if 6144 < e ∨ e < -6176 then ["clamped"] else []

theorem exlim_zero {E : List (Term × Term)} {F : Term} (h : CtxOk E 34 .half_up F)
    (s e : Int) (dg u b : Term) :
    «exponent_limits/5» (dec s 0 e) dg (.map E) u b = .ok (.tuple #[dec s 0 (clampE e), atoms (clampS e)]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq, Int.natCast_zero]
  simp only [ck_emax_emin h, ne_int_atom, Term.true, Lynx.Except.andAlso_true, cmp_gt, cmp_lt, etiny_any h,
    Lynx.Except.ok_bind, is_map_dec, Lynx.Except.guard_ok, update_exp_dec, Lynx.Except.pure_eq_ok]
  have et : (-6143 - ((34 : Nat) : Int) + 1) = -6176 := by omega
  rw [et]
  unfold clampE clampS
  by_cases hi : (6144 : Int) < e
  · simp [hi, boolT, atoms]
  · by_cases lo : e < (-6176 : Int)
    · simp [hi, lo, boolT, atoms]
    · simp [hi, lo, boolT, atoms]

theorem overflow_half_up {E : List (Term × Term)} {F : Term} (h : CtxOk E 34 .half_up F) (s c e : Int) :
    «overflow_result/2» (dec s c e) (.map E) = .ok (infT s) := by
  simp [«overflow_result/2», dec_keys_sign, ck_struct_round h, «overflow_to_infinity?/2», Mode.name,
    Term.isMember, atom_equalExact]

theorem exlim_nz {E : List (Term × Term)} {F : Term} (h : CtxOk E 34 .half_up F)
    (s : Int) (q : Nat) (e : Int) (dg : Int) (s0 : Int) (c0 : Nat) (e0 : Int) (b : Bool) (q0 : q ≠ 0) :
    «exponent_limits/5» (dec s q e) (.integer dg) (.map E) (dec s0 c0 e0) (boolT b) =
      if 6144 < e + dg - 1 then .ok (.tuple #[infT s, atoms ["overflow", "inexact", "rounded"]])
      else if e + dg - 1 < -6143 ∨ (e + dg - 1 = -6143 ∧ e0 + ndig c0 - 1 < -6143) then
        «subnormal/3» (dec s0 c0 e0) (boolT b) (.map E)
      else .ok (.tuple #[dec s q e, atoms []]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ck_struct h,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ck_emax h,
    ck_emin h, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  split
  · rename_i heq; simp at heq; omega
  · by_cases hi : (6144 : Int) < e + dg - 1
    · simp [hi, overflow_half_up h, atoms]
    · by_cases lo : e + dg - 1 < (-6143 : Int)
      · simp [hi, lo]
      · by_cases t1 : e + dg - 1 = (-6143 : Int)
        · by_cases t2 : e0 + ndig c0 - 1 < (-6143 : Int)
          · simp [hi, lo, t1, t2, andAlso_bool]
          · simp [hi, lo, t1, t2, andAlso_bool, boolT, atoms]
        · simp [hi, lo, t1, andAlso_bool, boolT, atoms]

/-- The signals `subnormal/3` gives from the rounded coefficient `q`, whether
the rounding lost anything and the digits it dropped. -/
def subSig (q : Nat) (lost : Bool) (d : Nat) : List String :=
  if q = 0 then ["underflow", "subnormal", "inexact", "rounded", "clamped"]
  else if lost then ["underflow", "subnormal", "inexact", "rounded"]
  else if 0 < d then ["subnormal", "rounded"]
  else ["subnormal"]

theorem rq_zero (c : Nat) : rq c 0 = c := by
  unfold rq; simp [Nat.mod_one]

/-- Rounding off more digits than a coefficient has leaves zero. -/
theorem rq_small (c d : Nat) (hd : ndig c < d) : rq c d = 0 := by
  have lt : c < 10 ^ (d - 1) := Nat.lt_of_lt_of_le (ndig_lt c) (Nat.pow_le_pow_right (by omega) (by omega))
  have e : 10 ^ d = 10 ^ (d - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
  have lt2 : c < 10 ^ d := by rw [e]; omega
  unfold rq
  rw [Nat.div_eq_of_lt lt2, Nat.mod_eq_of_lt lt2]
  have : ¬ 10 ^ d ≤ 2 * c := by rw [e]; omega
  simp [this]

theorem subnormal_rq {E : List (Term × Term)} {F : Term} (h : CtxOk E 34 .half_up F)
    (s : Int) (c : Nat) (e : Int) (b : Bool) (c0 : c ≠ 0) (hb : b = true → 1 ≤ tinyDrop e) :
    «subnormal/3» (dec s c e) (boolT b) (.map E) =
      .ok (.tuple #[dec s (rq c (tinyDrop e)) (e + tinyDrop e),
        atoms (subSig (rq c (tinyDrop e)) (b || decide (c % 10 ^ tinyDrop e ≠ 0)) (tinyDrop e))]) := by
  rw [«subnormal/3»]
  simp only [dec_keys4, etiny_any h, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», max_int, cmp_eq,
    not_bool, andAlso_bool]
  have et : max (-6143 - ((34 : Nat) : Int) + 1 - e) 0 = (tinyDrop e : Int) := by unfold tinyDrop; omega
  rw [et]
  generalize hd : tinyDrop e = d at hb ⊢
  by_cases d0 : d = 0
  · subst d0
    have bf : b = false := by cases b; rfl; have := hb rfl; omega
    subst bf
    simp [rq_zero, subSig, c0, boolT, atoms, Nat.mod_one]
  have df : (decide ((d : Int) = 0) && !b) = false := by simp; omega
  rw [df]
  by_cases big : ndig c < d
  · have dd : «drop_digits/3» (.integer c) (.integer d) (boolT b) = .ok (.tuple #[.integer 0, .integer 0, Term.true]) := by
      rw [«drop_digits/3»]
      have : (ndig c : Int) < d := by omega
      simp [coef_length_nat, cmp_gt, this, boolT]
    rw [show (Term.true : Term) = boolT true from rfl, show (Term.integer 0 : Term) = .integer ((0 : Nat) : Int) from rfl] at dd
    simp only [boolT_false, dd, ck_round h, show Term.atom "half_up" = Term.atom Mode.half_up.name from rfl, increment_any, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
      guard_member_bool, Mode.name, incC]
    rw [rq_small c d big]
    have pos : (0 : Int) < d := by omega
    simp [subSig, cmp_eq, cmp_ne, orElse_bool, guard_bool_ne, cmp_gt, boolT, atoms, Term.true, pos,
      Lynx.Except.guard_ok, Lynx.Except.orElse]
  · have kn : d ≤ ndig c := by omega
    have k1 : 1 ≤ d := by omega
    simp only [boolT_false, drop_eqA c d kn b, split_eqA c d k1 b, ck_round h, increment_any,
      Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, guard_member_bool]
    have hq : (c / 10 ^ d + if incC .half_up s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1))
        (b || decide (c % 10 ^ (d - 1) ≠ 0)) then 1 else 0) = rq c d := by
      unfold rq incC
      have gi := guard_iff c d k1
      by_cases g : 5 ≤ c % 10 ^ d / 10 ^ (d - 1)
      · simp [g, gi.mp g]
      · have : ¬ 10 ^ d ≤ 2 * (c % 10 ^ d) := fun h' => g (gi.mpr h')
        simp [g, this]
    have hl : (!decide (((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int) = 0) || (b || decide (c % 10 ^ (d - 1) ≠ 0))) =
        (b || decide (c % 10 ^ d ≠ 0)) := by
      have ms := mod_split c d k1
      have z : (((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int) = 0) ↔ c % 10 ^ d / 10 ^ (d - 1) = 0 := by omega
      cases b <;> simp only [z, Bool.false_or, Bool.true_or, Bool.or_true] <;>
        rw [Bool.eq_iff_iff] <;> simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] <;> omega
    generalize hi : incC .half_up s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1)) (b || decide (c % 10 ^ (d - 1) ≠ 0)) = inc at hq
    obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, rq c d = q1 := ⟨_, rfl⟩
    rw [hq1] at hq
    have sig : (if inc = true then Erlang.erlang.«+/2» (Term.integer ((c / 10 ^ d : Nat) : Int)) (Term.integer 1)
        else Except.ok (Term.integer ((c / 10 ^ d : Nat) : Int))) = Except.ok (Term.integer q1) := by
      rw [← hq]; cases inc <;> simp
    rw [sig, hq1]
    simp only [Lynx.Except.ok_bind, cmp_eq, cmp_ne, orElse_bool, guard_bool_ne, cmp_gt,
      Erlang.erlang.«+/2_integers», hl]
    have pos : decide ((0 : Int) < d) = true := by simp; omega
    rw [pos]
    unfold subSig
    by_cases z : q1 = 0
    · simp [z, boolT, atoms]
    · have z' : decide ((q1 : Int) = 0) = false := by simp; omega
      rw [z']
      cases (b || decide (c % 10 ^ d ≠ 0)) <;> simp [z, boolT, atoms, show 0 < d by omega]

end DecimalLaws
