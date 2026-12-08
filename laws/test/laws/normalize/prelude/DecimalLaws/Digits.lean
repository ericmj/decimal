module

public import Lynx

@[expose] public section

/-!
Arithmetic models of the digit count of a coefficient and of stripping its
trailing zeros, which the translated `coef_length/1` and
`strip_trailing_zeros/2` compute.
-/

namespace DecimalLaws

/-- The number of decimal digits of a natural number, `1` for zero. -/
def ndigits (c : Nat) : Nat := if c < 10 then 1 else ndigits (c / 10) + 1
termination_by c
decreasing_by omega

theorem ndigits_pos (c : Nat) : 1 ≤ ndigits c := by
  rw [ndigits]; split <;> omega

theorem ndigits_unique (d : Nat) : ∀ c, 1 ≤ d → 10 ^ (d - 1) ≤ c → c < 10 ^ d → ndigits c = d := by
  induction d with
  | zero => intro c h; omega
  | succ d ih =>
    intro c _ lo hi
    rw [ndigits]
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · simp at hi; simp [hi]
    · have p : 10 ^ d = 10 ^ (d - 1) * 10 := by
        rw [← Nat.pow_succ]; congr 1; omega
      simp only [Nat.add_sub_cancel] at lo
      rw [Nat.pow_succ] at hi
      have big : ¬ c < 10 := by
        have : 0 < 10 ^ (d - 1) := Nat.pow_pos (by omega)
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false big), ih (c / 10) pos (by omega) (by omega)]

theorem ndigits_lt (c : Nat) : c < 10 ^ ndigits c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [ndigits]
    split
    · simpa
    · have := ih (c / 10) (by omega)
      rw [Nat.pow_succ]; omega

theorem ndigits_le (c : Nat) (pos : 0 < c) : 10 ^ (ndigits c - 1) ≤ c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [ndigits]
    split
    · simpa
    · have := ih (c / 10) (by omega)
      simp only [Nat.add_sub_cancel]
      have one := ndigits_pos (c / 10)
      have p : 10 ^ ndigits (c / 10) = 10 ^ (ndigits (c / 10) - 1) * 10 := by
        rw [← Nat.pow_succ]; congr 1; omega
      omega

theorem ndigits_le_of_lt (c d : Nat) (one : 1 ≤ d) (h : c < 10 ^ d) : ndigits c ≤ d := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · rw [ndigits]; simp; omega
  · have lo := ndigits_le c pos
    have : 10 ^ (ndigits c - 1) < 10 ^ d := by omega
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp this
    have := ndigits_pos c
    omega

theorem ndigits_mul (c k : Nat) (pos : 0 < c) : ndigits (c * 10 ^ k) = ndigits c + k := by
  have lo := ndigits_le c pos
  have hi := ndigits_lt c
  have one := ndigits_pos c
  apply ndigits_unique
  · omega
  · have : ndigits c + k - 1 = (ndigits c - 1) + k := by omega
    rw [this, Nat.pow_add]
    exact Nat.mul_le_mul_right _ lo
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by omega))

/-- A coefficient and exponent with the coefficient's trailing zeros moved to
the exponent, and zero as `{0, 0}`. -/
def strip (c : Nat) (e : Int) : Nat × Int :=
  if c = 0 then (0, 0) else if c % 10 = 0 then strip (c / 10) (e + 1) else (c, e)
termination_by c
decreasing_by omega

theorem strip_spec (c : Nat) (e : Int) (pos : 0 < c) :
    ∃ k : Nat, c = (strip c e).1 * 10 ^ k ∧ (strip c e).2 = e + k ∧
      (strip c e).1 % 10 ≠ 0 ∧ 0 < (strip c e).1 := by
  induction c using Nat.strongRecOn generalizing e with
  | ind c ih =>
    rw [strip]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    split
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih (c / 10) (by omega) (e + 1) (by omega)
      refine ⟨k + 1, ?_, ?_, h3, h4⟩
      · rw [Nat.pow_succ, ← Nat.mul_assoc, ← h1]; omega
      · rw [h2]; push_cast; omega
    · exact ⟨0, by simp, by simp, by assumption, pos⟩

theorem strip_mul (q : Nat) (pos : 0 < q) (k : Nat) (e : Int) :
    strip (q * 10 ^ k) e = strip q (e + k) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    have p : 0 < q * 10 ^ k := Nat.mul_pos pos (Nat.pow_pos (by omega))
    rw [strip, ite_eq_right_of_eq_false _ _ (eq_false (by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega))]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega))]
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega), ih]
    congr 1; push_cast; omega

theorem strip_step (c : Nat) (e : Int) (nonzero : c ≠ 0) (h : c % 10 = 0) :
    strip c e = strip (c / 10) (e + 1) := by
  rw [strip, ite_eq_right_of_eq_false _ _ (eq_false nonzero), ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem strip_self (c : Nat) (e : Int) (h : c % 10 ≠ 0) : strip c e = (c, e) := by
  rw [strip, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false h)]

end DecimalLaws
