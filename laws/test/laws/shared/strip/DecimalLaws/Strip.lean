module

public import Lynx
public import Elixir.Decimal

@[expose] public section

open Lynx

/-!
`strip_trailing_zeros/2` computes `strip`, which moves the trailing zeros of a
coefficient to the exponent.
-/

namespace DecimalLaws

open Elixir.Decimal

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

theorem strip_one_code (c : Nat) (e : Int) :
    «strip_trailing_zeros_one/2» (.integer c) (.integer e) =
      .ok (.tuple #[.integer (strip c e).1, .integer (strip c e).2]) := by
  induction c using Nat.strongRecOn generalizing e with
  | ind c ih =>
    rw [«strip_trailing_zeros_one/2».eq_def]
    split
    · rename_i h
      simp at h; subst h
      simp [strip]
    · rename_i hne
      have hne' : c ≠ 0 := by intro h; subst h; exact hne rfl
      by_cases h10 : c % 10 = 0
      · have h10' : (c : Int) % 10 = 0 := by omega
        have hdiv : (c : Int) / 10 = ((c / 10 : Nat) : Int) := by omega
        simp [h10']
        rw [hdiv, ih (c / 10) (by omega), strip_step c e hne' h10]
      · have h10' : ¬ (c : Int) % 10 = 0 := by omega
        simp [h10']
        rw [strip_self c e h10]
        exact ⟨rfl, rfl⟩

theorem strip_code (c : Nat) (e : Int) :
    «strip_trailing_zeros/2» (.integer c) (.integer e) =
      .ok (.tuple #[.integer (strip c e).1, .integer (strip c e).2]) := by
  induction c using Nat.strongRecOn generalizing e with
  | ind c ih =>
    rw [«strip_trailing_zeros/2».eq_def]
    by_cases big : 10000000000000000 ≤ c
    · have big' : (10000000000000000 : Int) ≤ c := by omega
      by_cases z : c % 10000000000000000 = 0
      · have z' : (c : Int) % 10000000000000000 = 0 := by omega
        have hdiv : (c : Int) / 10000000000000000 = ((c / 10000000000000000 : Nat) : Int) := by omega
        simp [big', z']
        rw [hdiv, ih _ (by omega)]
        have q : c = (c / 10000000000000000) * 10 ^ 16 := by omega
        conv => rhs; rw [q]
        rw [strip_mul _ (by omega)]
        rfl
      · have z' : ¬ (c : Int) % 10000000000000000 = 0 := by omega
        simp [big']
        split
        · rename_i h; simp at h; omega
        · exact strip_one_code c e
    · have big' : ¬ (10000000000000000 : Int) ≤ c := by omega
      simp [big']
      exact strip_one_code c e

end DecimalLaws
