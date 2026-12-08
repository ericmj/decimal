module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Pure
public import DecimalLaws.Strip

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The pure steps of `Decimal.div/2`: `div_adjust/2` scales the coefficients to
the same number of digits, the dividend's at least the divisor's, and
`div_calc/4` divides the scaled dividend by the divisor into 35 digits, or
fewer when the quotient is exact.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The coefficients `div_adjust/2` aligns and the power of ten it shifts them by. -/
def divAdj (A B : Nat) : Nat × Nat × Int :=
  if ndig A ≤ ndig B then
    if A * 10 ^ (ndig B - ndig A) < B then
      (A * 10 ^ (ndig B - ndig A) * 10, B, ((ndig B - ndig A : Nat) : Int) + 1)
    else (A * 10 ^ (ndig B - ndig A), B, ((ndig B - ndig A : Nat) : Int))
  else
    if A < B * 10 ^ (ndig A - ndig B) then
      (A * 10, B * 10 ^ (ndig A - ndig B), -((ndig A - ndig B : Nat) : Int) + 1)
    else (A, B * 10 ^ (ndig A - ndig B), -((ndig A - ndig B : Nat) : Int))

theorem div_adjust4_spec (A B : Nat) :
    «div_adjust/4» (.integer A) (.integer (ndig A)) (.integer B) (.integer (ndig B)) =
      .ok (.tuple #[.integer (divAdj A B).1, .integer (divAdj A B).2.1, .integer (divAdj A B).2.2]) := by
  unfold «div_adjust/4»
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», cmp_ge]
  unfold divAdj
  by_cases le : ndig A ≤ ndig B
  · have p := pow10_nat (ndig B - ndig A)
    rw [show ((ndig B : Int) - ndig A) = ((ndig B - ndig A : Nat) : Int) by omega] at *
    simp only [show decide ((0 : Int) ≤ ((ndig B - ndig A : Nat) : Int)) = true by simp, boolT_true, le,
      ite_true, p, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Lynx.Except.pure_eq_ok, cmp_lt]
    by_cases lt : A * 10 ^ (ndig B - ndig A) < B
    · rw [decide_eq_true (by exact_mod_cast lt)]
      simp [lt, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»]
    · rw [decide_eq_false (by exact_mod_cast lt)]
      simp [lt]
  · have p := pow10_nat (ndig A - ndig B)
    have n : ¬ (0 : Int) ≤ (ndig B : Int) - ndig A := by omega
    have g : -((ndig B : Int) - ndig A) = ((ndig A - ndig B : Nat) : Int) := by omega
    simp only [decide_eq_false n, boolT_false, le, ite_false, Erlang.erlang.«-/1_integer», g, p,
      Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Lynx.Except.pure_eq_ok, cmp_lt]
    by_cases lt : A < B * 10 ^ (ndig A - ndig B)
    · rw [decide_eq_true (by exact_mod_cast lt)]
      simp [lt, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»]
      omega
    · rw [decide_eq_false (by exact_mod_cast lt)]
      simp [lt]
      omega

theorem div_adjust2_spec (A B : Nat) :
    «div_adjust/2» (.integer A) (.integer B) =
      .ok (.tuple #[.integer (divAdj A B).1, .integer (divAdj A B).2.1, .integer (divAdj A B).2.2]) := by
  unfold «div_adjust/2»
  simp only [coef_length_nat, Lynx.Except.ok_bind, div_adjust4_spec]

/-- Two numbers with the same digit count are within a factor of ten of each other. -/
theorem same_digits (x y : Nat) (hy : 0 < y) (h : ndig x = ndig y) : x < 10 * y := by
  have lx := ndig_lt x
  have ly := ndig_le y hy
  have := ndig_pos y
  rw [h] at lx
  have e : 10 ^ ndig y = 10 * 10 ^ (ndig y - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  omega

theorem divAdj_props (A B : Nat) (hA : 0 < A) (hB : 0 < B) (hA' : A < 10 ^ 34) (hB' : B < 10 ^ 34) :
    ∃ k1 k2 : Nat, (divAdj A B).1 = A * 10 ^ k1 ∧ (divAdj A B).2.1 = B * 10 ^ k2 ∧
      (divAdj A B).2.2 = (k1 : Int) - k2 ∧ (divAdj A B).2.1 ≤ (divAdj A B).1 ∧
      (divAdj A B).1 < 10 * (divAdj A B).2.1 ∧ k1 ≤ 34 ∧ k2 ≤ 33 := by
  have nA := ndig_le_of_lt A 34 (by omega) hA'
  have nB := ndig_le_of_lt B 34 (by omega) hB'
  have pA := ndig_pos A
  have pB := ndig_pos B
  unfold divAdj
  by_cases le : ndig A ≤ ndig B
  · have m := ndig_mul A (ndig B - ndig A) hA
    have pw : 0 < 10 ^ (ndig B - ndig A) := Nat.pos_of_ne_zero (by simp)
    have ap : 0 < A * 10 ^ (ndig B - ndig A) := Nat.mul_pos hA pw
    simp only [le, ite_true]
    by_cases lt : A * 10 ^ (ndig B - ndig A) < B
    · simp only [lt, ite_true]
      refine ⟨ndig B - ndig A + 1, 0, by rw [Nat.pow_succ, Nat.mul_assoc], by simp, by omega, ?_, ?_, by omega,
        by omega⟩
      · have := same_digits B (A * 10 ^ (ndig B - ndig A)) ap (by omega)
        omega
      · omega
    · simp only [lt, ite_false]
      refine ⟨ndig B - ndig A, 0, rfl, by simp, by omega, by omega, ?_, by omega, by omega⟩
      exact same_digits _ B hB (by omega)
  · have m := ndig_mul B (ndig A - ndig B) hB
    have pw : 0 < 10 ^ (ndig A - ndig B) := Nat.pos_of_ne_zero (by simp)
    have bp : 0 < B * 10 ^ (ndig A - ndig B) := Nat.mul_pos hB pw
    simp only [le, ite_false]
    by_cases lt : A < B * 10 ^ (ndig A - ndig B)
    · simp only [lt, ite_true]
      refine ⟨1, ndig A - ndig B, by simp, rfl, by omega, ?_, by omega, by omega, by omega⟩
      have := same_digits (B * 10 ^ (ndig A - ndig B)) A hA (by omega)
      omega
    · simp only [lt, ite_false]
      refine ⟨0, ndig A - ndig B, by simp, rfl, by omega, by omega, ?_, by omega, by omega⟩
      exact same_digits A _ bp (by omega)

/-- The number of trailing zeros an exact quotient drops. -/
def stripK (C : Nat) (adj : Int) : Int := min (strip C 0).2 (adj + 34)

/-- What `div_calc/4` returns for aligned coefficients in the default precision. -/
def divCalcT (a b : Nat) (adj : Int) : Term :=
  if a * 10 ^ 34 % b ≠ 0 then
    .tuple #[.integer (a * 10 ^ 34 / b : Nat), .integer (adj + 34), .integer (a * 10 ^ 34 % b : Nat),
      atoms ["inexact", "rounded"], .integer 35]
  else if adj + 34 < 0 then
    .tuple #[.integer (a * 10 ^ 34 / b : Nat), .integer (adj + 34), .integer 0,
      atoms ["inexact", "rounded"], .integer 35]
  else
    .tuple #[.integer (((strip (a * 10 ^ 34 / b) 0).1 : Int) *
        10 ^ ((strip (a * 10 ^ 34 / b) 0).2 - stripK (a * 10 ^ 34 / b) adj).toNat),
      .integer (adj + 34 - stripK (a * 10 ^ 34 / b) adj), .integer 0, .nil, .atom "nil"]

theorem div_calc_spec (a b : Nat) (adj : Int) (hb : 0 < b) :
    «div_calc/4» (.integer a) (.integer b) (.integer adj) (.integer 34) = .ok (divCalcT a b adj) := by
  unfold «div_calc/4» divCalcT
  have p34 : «pow10/1» (.integer 34) = .ok (.integer (10 ^ 34)) := pow10_nat 34
  have sc : (a : Int) * 10 ^ 34 = ((a * 10 ^ 34 : Nat) : Int) := by simp
  simp only [p34, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», sc, div_nat _ _ (by omega : b ≠ 0),
    rem_nat _ _ (by omega : b ≠ 0), cmp_ne, Erlang.erlang.«+/2_integers»]
  by_cases r0 : a * 10 ^ 34 % b = 0
  · rw [decide_eq_true (by exact_mod_cast r0 : ((a * 10 ^ 34 % b : Nat) : Int) = 0)]
    simp only [Bool.not_true, boolT_false, r0, ne_eq, not_true_eq_false, ite_false, cmp_lt,
      Lynx.Except.ok_bind]
    by_cases neg : adj + 34 < 0
    · rw [decide_eq_true neg]
      simp [neg, atoms]
    · rw [decide_eq_false neg]
      simp only [boolT_false, neg, ite_false, strip_code, Lynx.Except.ok_bind, min_int,
        Erlang.erlang.«-/2_integers»]
      rw [pow10_int _ (by omega)]
      unfold stripK
      simp
  · rw [decide_eq_false (by exact_mod_cast r0 : ¬ ((a * 10 ^ 34 % b : Nat) : Int) = 0)]
    simp [r0, atoms]

theorem ten_mul_pow (b n : Nat) : 10 * b * 10 ^ n = 10 ^ (n + 1) * b := by
  rw [Nat.pow_succ]; grind

/-- The quotient of aligned coefficients scaled by `10 ^ 34` has 35 digits. -/
theorem quot_digits (a b : Nat) (bpos : 0 < b) (hba : b ≤ a) (hab : a < 10 * b) :
    10 ^ 34 ≤ a * 10 ^ 34 / b ∧ a * 10 ^ 34 / b < 10 ^ 35 ∧ ndig (a * 10 ^ 34 / b) = 35 := by
  have h1 : 10 ^ 34 ≤ a * 10 ^ 34 / b :=
    (Nat.le_div_iff_mul_le bpos).mpr (by rw [Nat.mul_comm (10 ^ 34)]; exact Nat.mul_le_mul_right _ hba)
  have h2 : a * 10 ^ 34 / b < 10 ^ 35 := by
    apply (Nat.div_lt_iff_lt_mul bpos).mpr
    have := Nat.mul_lt_mul_of_pos_right hab (show 0 < 10 ^ 34 from Nat.pos_of_ne_zero (by simp))
    rw [ten_mul_pow] at this
    exact this
  exact ⟨h1, h2, ndig_eq _ 35 (by omega) h1 h2⟩

end DecimalLaws
