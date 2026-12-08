module

public import Lynx
public import DecimalLaws.Digits
public import DecimalLaws.DivCalc

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
The arithmetic behind `integer_division/6`: with the operands aligned at the
smaller exponent, `N = A * 10 ^ p` divided by `D = B * 10 ^ q`, each of the
digit-count tests it makes before dividing either finds a zero quotient, finds
one too large, or leaves the quotient of the coefficients `div_adjust/4`
scales, which is `N / D`.
-/

namespace DecimalLaws

theorem pow_pos10 (n : Nat) : 0 < 10 ^ n := Nat.pow_pos (by omega)

/-- Floor division is unchanged by scaling a fraction to an equal one. -/
theorem div_cross (x b N D : Nat) (hb : 0 < b) (hD : 0 < D) (h : x * D = N * b) : x / b = N / D := by
  rw [← Nat.mul_div_mul_right x b hD, h, Nat.mul_comm b D, Nat.mul_div_mul_right N D hb]

theorem gap_neg (A B p q : Nat) (hB0 : 0 < B) (h : p + ndig A < q + ndig B) :
    A * 10 ^ p < B * 10 ^ q := by
  have l1 := ndig_lt A
  have l2 := ndig_le B hB0
  have := ndig_pos B
  calc A * 10 ^ p < 10 ^ ndig A * 10 ^ p := Nat.mul_lt_mul_of_pos_right l1 (pow_pos10 _)
    _ = 10 ^ (ndig A + p) := (Nat.pow_add _ _ _).symm
    _ ≤ 10 ^ (ndig B - 1 + q) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 10 ^ (ndig B - 1) * 10 ^ q := Nat.pow_add _ _ _
    _ ≤ B * 10 ^ q := Nat.mul_le_mul_right _ l2

theorem gap_big (A B p q : Nat) (hA0 : 0 < A) (h : q + ndig B + 35 < p + ndig A) :
    B * 10 ^ q * 10 ^ 34 < A * 10 ^ p := by
  have l1 := ndig_le A hA0
  have l2 := ndig_lt B
  have := ndig_pos A
  calc B * 10 ^ q * 10 ^ 34 < 10 ^ ndig B * 10 ^ q * 10 ^ 34 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right l2 (pow_pos10 _)) (pow_pos10 _)
    _ = 10 ^ (ndig B + q + 34) := by rw [Nat.pow_add, Nat.pow_add]
    _ ≤ 10 ^ (ndig A - 1 + p) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 10 ^ (ndig A - 1) * 10 ^ p := Nat.pow_add _ _ _
    _ ≤ A * 10 ^ p := Nat.mul_le_mul_right _ l1

/-- The quotient of the aligned operands relates to the quotient of the scaled coefficients. -/
theorem cross_id (A B p q k1 k2 : Nat) :
    A * 10 ^ p * (B * 10 ^ k2) * 10 ^ (k1 + q) = B * 10 ^ q * (A * 10 ^ k1) * 10 ^ (p + k2) := by
  rw [Nat.pow_add, Nat.pow_add]; grind

theorem dig_le0 (A B p q k1 k2 : Nat) (hab : A * 10 ^ k1 < 10 * (B * 10 ^ k2)) (h : p + k2 + 1 ≤ q + k1) :
    A * 10 ^ p < B * 10 ^ q := by
  have h1 : A * 10 ^ p * 10 ^ k1 < B * 10 ^ q * 10 ^ k1 :=
    calc A * 10 ^ p * 10 ^ k1 = A * 10 ^ k1 * 10 ^ p := by grind
      _ < 10 * (B * 10 ^ k2) * 10 ^ p := Nat.mul_lt_mul_of_pos_right hab (pow_pos10 _)
      _ = B * 10 ^ (p + k2 + 1) := by rw [Nat.pow_succ, Nat.pow_add]; grind
      _ ≤ B * 10 ^ (q + k1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
      _ = B * 10 ^ q * 10 ^ k1 := by rw [Nat.pow_add, Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem dig_big (A B p q k1 k2 : Nat) (hB0 : 0 < B) (hba : B * 10 ^ k2 ≤ A * 10 ^ k1)
    (h : q + k1 + 35 ≤ p + k2) : B * 10 ^ q * 10 ^ 34 < A * 10 ^ p := by
  have h1 : B * 10 ^ q * 10 ^ 34 * 10 ^ k1 < A * 10 ^ p * 10 ^ k1 :=
    calc B * 10 ^ q * 10 ^ 34 * 10 ^ k1 < B * 10 ^ q * 10 ^ 34 * 10 ^ k1 * 10 := by
          have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB0 (pow_pos10 q)) (pow_pos10 34)) (pow_pos10 k1)
          generalize B * 10 ^ q * 10 ^ 34 * 10 ^ k1 = X at *
          omega
      _ = B * 10 ^ (q + k1 + 35) := by
          rw [show q + k1 + 35 = q + 34 + k1 + 1 by omega, Nat.pow_succ, Nat.pow_add, Nat.pow_add]; grind
      _ ≤ B * 10 ^ (p + k2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
      _ = B * 10 ^ k2 * 10 ^ p := by rw [Nat.pow_add]; grind
      _ ≤ A * 10 ^ k1 * 10 ^ p := Nat.mul_le_mul_right _ hba
      _ = A * 10 ^ p * 10 ^ k1 := by grind
  exact Nat.lt_of_mul_lt_mul_right h1

theorem dig_ok (A B p q k1 k2 j : Nat) (hB0 : 0 < B) (hba : B * 10 ^ k2 ≤ A * 10 ^ k1)
    (h : p + k2 = q + k1 + j) :
    A * 10 ^ k1 * 10 ^ j / (B * 10 ^ k2) = A * 10 ^ p / (B * 10 ^ q) ∧
      1 ≤ A * 10 ^ k1 * 10 ^ j / (B * 10 ^ k2) := by
  have bp : 0 < B * 10 ^ k2 := Nat.mul_pos hB0 (pow_pos10 _)
  refine ⟨div_cross _ _ _ _ bp (Nat.mul_pos hB0 (pow_pos10 _)) ?_, ?_⟩
  · have e : 10 ^ (k1 + j + q) = 10 ^ (p + k2) := by rw [h]; congr 1; omega
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_add] at e
    grind
  · apply (Nat.le_div_iff_mul_le bp).mpr
    rw [Nat.one_mul]
    exact Nat.le_trans hba (Nat.le_mul_of_pos_right _ (pow_pos10 _))

end DecimalLaws
