module

public import Lynx
public import DecimalLaws.Digits
public import DecimalLaws.DivRound
public import DecimalLaws.SqrtCode
public import DecimalLaws.SqrtCheck

@[expose] public section

open Lynx

/-!
The root `sqrt/1` returns, as arithmetic. The scaled operand has 69 or 70
digits, so its integer square root has 35 (`sqrtR_digits`). An exact root
divided back by the scale squares to the coefficient (`exact_root`), and an
inexact one rounded to 34 digits with `:half_up` is within half a unit of the
true root (`inexact_root`). Either way the root is good for the checks of the
laws (`sqrtQE_good`).
-/

namespace DecimalLaws

/-- The coefficient and exponent `sqrt/1` returns for `c * 10 ^ e`. -/
def sqrtQE (c : Nat) (e : Int) : Nat × Int :=
  if (sqrtPre c e).2.2 then (rq (sqrtPre c e).1, (sqrtPre c e).2.1 + 1 + rc (sqrtPre c e).1)
  else ((sqrtPre c e).1, (sqrtPre c e).2.1)

theorem sqrtN_lo (c : Nat) (e : Int) (c0 : 1 ≤ c) (hc : c < 10 ^ 34) : 10 ^ 68 ≤ sqrtN c e := by
  have n34 : ndig c ≤ 34 := ndig_le_of_lt c 34 (by omega) hc
  have nl := ndig_le c c0
  have n1 := ndig_pos c
  have key : ∃ a, 10 ^ a ≤ sqrtCoef c e ∧ 68 ≤ a + 2 * sqrtShift c e := by
    unfold sqrtCoef sqrtShift
    split
    · exact ⟨ndig c - 1, nl, by omega⟩
    · refine ⟨ndig c, ?_, by omega⟩
      have : 10 ^ ndig c = 10 ^ (ndig c - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
      omega
  obtain ⟨a, ha, hs⟩ := key
  unfold sqrtN
  calc 10 ^ 68 ≤ 10 ^ (a + 2 * sqrtShift c e) := Nat.pow_le_pow_right (by omega) hs
    _ = 10 ^ a * 10 ^ (2 * sqrtShift c e) := Nat.pow_add _ _ _
    _ ≤ sqrtCoef c e * 10 ^ (2 * sqrtShift c e) := Nat.mul_le_mul_right _ ha

theorem sqrtR_range (n : Nat) (lo : 10 ^ 68 ≤ n) (hi : n < 10 ^ 70) :
    10 ^ 34 ≤ Nat.sqrt n ∧ Nat.sqrt n < 10 ^ 35 := by
  constructor
  · exact sqrt_le_of_sq (by rw [← Nat.pow_add]; exact lo)
  · exact sqrt_lt_of_lt_sq (by rw [← Nat.pow_add]; exact hi)

/-- An exact root of a scaled operand is the root of the coefficient, scaled. -/
theorem exact_root (c' s R : Nat) (h : R * R = c' * 10 ^ (2 * s)) :
    R / 10 ^ s * (R / 10 ^ s) = c' ∧ R = R / 10 ^ s * 10 ^ s := by
  have p : 0 < 10 ^ s := Nat.pow_pos (by omega)
  have dv : 10 ^ s ∣ R := by
    apply (Nat.pow_dvd_pow_iff (n := 2) (by omega)).mp
    refine ⟨c', ?_⟩
    rw [Nat.pow_two, h, ← Nat.pow_mul, Nat.mul_comm s 2, Nat.mul_comm]
  obtain ⟨Q, rfl⟩ := dv
  rw [Nat.mul_div_cancel_left _ p]
  refine ⟨?_, by rw [Nat.mul_comm]⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p p)
  rw [show 2 * s = s + s by omega, Nat.pow_add] at h
  rw [← h]
  grind

/-- Rounding an inexact root `R` to its leading 34 digits with `:half_up`:
`t + 5` is ten times the rounded value, and the operand lies between the
squares of `t` and of `t + 10`. -/
theorem rinc_sq (R n : Nat) (h1 : R * R < n) (h2 : n < (R + 1) * (R + 1)) (hR : 10 ≤ R) :
    ∃ t, t + 5 = 10 * rinc R ∧ t * t ≤ n ∧ n < (t + 10) * (t + 10) := by
  unfold rinc
  split
  · refine ⟨10 * (R / 10) + 5, by omega, ?_, ?_⟩
    · exact Nat.le_trans (Nat.mul_self_le_mul_self (by omega)) (Nat.le_of_lt h1)
    · exact Nat.lt_of_lt_of_le h2 (Nat.mul_self_le_mul_self (by omega))
  · refine ⟨10 * (R / 10) - 5, by omega, ?_, ?_⟩
    · exact Nat.le_trans (Nat.mul_self_le_mul_self (by omega)) (Nat.le_of_lt h1)
    · exact Nat.lt_of_lt_of_le h2 (Nat.mul_self_le_mul_self (by omega))

/-- The carry of the rounding as a natural number. -/
def rcN (C : Nat) : Nat := if rinc C = 10 ^ 34 then 1 else 0

theorem rc_eq (C : Nat) : rc C = (rcN C : Int) := by
  unfold rc rcN; split <;> rfl

theorem inexact_root (R n : Nat) (h1 : R * R < n) (h2 : n < (R + 1) * (R + 1)) (lo : 10 ^ 34 ≤ R)
    (hi : R < 10 ^ 35) :
    1 ≤ rq R ∧ rq R < 10 ^ 34 ∧ 10 ^ 33 ≤ rq R ∧
      (2 * rq R - 1) * (2 * rq R - 1) * 100 ^ (1 + rcN R) ≤ 4 * n ∧
      4 * n < (2 * rq R + 1) * (2 * rq R + 1) * 100 ^ (1 + rcN R) ∧
      ¬ (rq R * rq R * 100 ^ (1 + rcN R) = n) := by
  have g := rinc_ge R
  have l := rinc_le R
  obtain ⟨t, ht, t1, t2⟩ := rinc_sq R n h1 h2 (by omega)
  have nsq : ∀ m, m * m ≠ n := by
    intro m hm
    by_cases hmR : m ≤ R
    · have := Nat.mul_self_le_mul_self hmR; omega
    · have := Nat.mul_self_le_mul_self (by omega : R + 1 ≤ m); omega
  unfold rq rcN
  by_cases top : rinc R = 10 ^ 34
  · simp only [top, ite_true]
    have tv : t = 10 ^ 35 - 5 := by omega
    subst tv
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
    · exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 4 t1)
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left t2 (by decide)) (by decide)
    · intro h; apply nsq (10 ^ 33 * 100); rw [← h]
  · simp only [top, ite_false]
    have r34 : rinc R < 10 ^ 34 := by omega
    obtain ⟨q1, hq1⟩ : ∃ q1, 2 * rinc R = q1 + 1 := ⟨2 * rinc R - 1, by omega⟩
    have tq : t = 5 * q1 := by omega
    subst tq
    refine ⟨by omega, r34, by omega, ?_, ?_, ?_⟩
    · rw [show 2 * rinc R - 1 = q1 by omega]; grind
    · rw [show 2 * rinc R + 1 = q1 + 2 by omega]; grind
    · intro h; apply nsq (rinc R * 10); rw [← h]; grind

theorem sqrtN_split (c : Nat) (e : Int) :
    ∃ a : Nat, c * 10 ^ a = sqrtN c e ∧ e = 2 * (e / 2 - sqrtShift c e) + a ∧
      (sqrtCoef c e = c * 10 ^ (a - 2 * sqrtShift c e)) ∧ a - 2 * sqrtShift c e ≤ 1 ∧
      e = 2 * (e / 2) + (a - 2 * sqrtShift c e) := by
  unfold sqrtN sqrtCoef
  split
  · exact ⟨2 * sqrtShift c e, rfl, by omega, by simp, by omega, by omega⟩
  · refine ⟨2 * sqrtShift c e + 1, by rw [Nat.pow_succ, Nat.mul_comm (10 ^ _) 10, ← Nat.mul_assoc],
      by omega, by simp, by omega, by omega⟩

/-- The root `sqrt/1` returns is good for the checks of the laws, with the
operand at the scale of the root's square given explicitly, and is exact
exactly when no rounding happens. -/
theorem sqrtQE_good (c : Nat) (e : Int) (c0 : 1 ≤ c) (hc : c < 10 ^ 34) :
    RootGood (sqrtQE c e).1 (sqrtQE c e).2 c e ∧
    ∃ a b j N : Nat, c * 10 ^ a = N * 10 ^ b ∧ e + b = 2 * ((sqrtQE c e).2 - j) + a ∧
      ((sqrtQE c e).1 * (sqrtQE c e).1 * 100 ^ j = N ↔ (sqrtPre c e).2.2 = false) := by
  obtain ⟨-, -, n1, n2⟩ := sqrt_shift_range c e c0 hc
  have nlo := sqrtN_lo c e c0 hc
  obtain ⟨Rlo, Rhi⟩ := sqrtR_range _ nlo n2
  obtain ⟨a, ha, hea, hco, ha1, hea2⟩ := sqrtN_split c e
  have hR1 := Nat.sqrt_le (sqrtN c e)
  have hR2 := Nat.lt_succ_sqrt (sqrtN c e)
  have hNdef : sqrtN c e = sqrtCoef c e * 10 ^ (2 * sqrtShift c e) := rfl
  unfold sqrtQE sqrtPre sqrtPre6
  generalize sqrtShift c e = s at *
  generalize hn : sqrtN c e = n at *
  by_cases ex : Nat.sqrt n * Nat.sqrt n = n
  · simp only [ex, ite_true, Bool.false_eq_true, ite_false]
    obtain ⟨sq, -⟩ := exact_root (sqrtCoef c e) s (Nat.sqrt n) (by rw [ex]; exact hNdef)
    generalize Nat.sqrt n / 10 ^ s = Q at *
    rw [hco] at sq
    have Q1 : 1 ≤ Q := by
      rcases Nat.eq_zero_or_pos Q with h | h
      · have : 0 < c * 10 ^ (a - 2 * s) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
        rw [← sq, h] at this; simp at this
      · exact h
    have Q18 : Q < 10 ^ 34 := by
      apply Nat.lt_of_not_le; intro h
      have := Nat.mul_self_le_mul_self h
      have : c * 10 ^ (a - 2 * s) < 10 ^ 34 * 10 ^ 34 := by
        have : 10 ^ (a - 2 * s) ≤ 10 := by
          rcases (by omega : a - 2 * s = 0 ∨ a - 2 * s = 1) with h | h <;> rw [h] <;> decide
        calc c * 10 ^ (a - 2 * s) ≤ c * 10 := Nat.mul_le_mul_left _ this
          _ < 10 ^ 34 * 10 ^ 34 := by omega
      omega
    refine ⟨⟨Q1, Q18, a - 2 * s, 0, 0, Q * Q, by rw [sq]; simp, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      a - 2 * s, 0, 0, Q * Q, by rw [sq]; simp, ?_, by simp⟩ <;> push_cast <;> omega
  · have lt1 : Nat.sqrt n * Nat.sqrt n < n := Nat.lt_of_le_of_ne hR1 ex
    simp only [ex, ite_false, ite_true]
    obtain ⟨q1, q2, q3, b1, b2, b3⟩ := inexact_root (Nat.sqrt n) n lt1 hR2 Rlo Rhi
    rw [rc_eq]
    have he : e + (0 : Nat) = 2 * (e / 2 - s + 1 + (rcN (Nat.sqrt n) : Int) - ((1 + rcN (Nat.sqrt n) : Nat) : Int)) + a := by
      push_cast; omega
    refine ⟨⟨q1, q2, a, 0, 1 + rcN (Nat.sqrt n), n, by rw [ha]; simp, he, Or.inr ⟨b1, b2, b3, q3⟩⟩,
      a, 0, 1 + rcN (Nat.sqrt n), n, by rw [ha]; simp, he, by simp [b3]⟩

/-- The root of an exact square at an even exponent is its root at half the
exponent. -/
theorem sqrtQE_square (r : Nat) (f : Int) : sqrtQE (r * r) (2 * f) = (r, f) := by
  have he : (2 * f) % 2 = 0 := by omega
  have hco : sqrtCoef (r * r) (2 * f) = r * r := by simp [sqrtCoef, he]
  have hn : sqrtN (r * r) (2 * f) = r * 10 ^ sqrtShift (r * r) (2 * f) * (r * 10 ^ sqrtShift (r * r) (2 * f)) := by
    unfold sqrtN
    rw [hco, show 2 * sqrtShift (r * r) (2 * f) = sqrtShift (r * r) (2 * f) + sqrtShift (r * r) (2 * f) by omega,
      Nat.pow_add, Nat.mul_mul_mul_comm]
  have hR : Nat.sqrt (sqrtN (r * r) (2 * f)) = r * 10 ^ sqrtShift (r * r) (2 * f) := by rw [hn, sqrt_sq]
  unfold sqrtQE sqrtPre sqrtPre6
  rw [hR, ← hn]
  simp only [ite_true, Bool.false_eq_true, ite_false, Nat.mul_div_cancel _ (Nat.pow_pos (by omega : 0 < 10))]
  congr 1
  omega

end DecimalLaws
