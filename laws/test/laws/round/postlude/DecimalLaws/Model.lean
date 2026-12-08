module

public import Lynx

@[expose] public section

/-!
`round/3` on a finite decimal as integer arithmetic. Rounding the coefficient
`c` at exponent `e` to the exponent `t` keeps it scaled up when `t ≤ e`, and
otherwise divides it by `10 ^ (t - e)` and adds one when the rounding mode
says so for the sign, the quotient and the remainder.
-/

namespace DecimalLaws

/-- The rounding modes `round/3` accepts. -/
inductive Mode where
  | down | half_up | half_even | ceiling | floor | half_down | up
  deriving DecidableEq

/-- Whether the quotient `q` with remainder `ρ` of a division by `U` is
incremented in mode `m` for sign `s`. -/
def incM : Mode → Int → Nat → Nat → Nat → Bool
  | .down, _, _, _, _ => false
  | .up, _, _, ρ, _ => decide (ρ ≠ 0)
  | .ceiling, s, _, ρ, _ => decide (s = 1) && decide (ρ ≠ 0)
  | .floor, s, _, ρ, _ => decide (s = -1) && decide (ρ ≠ 0)
  | .half_up, _, _, ρ, U => decide (U ≤ 2 * ρ)
  | .half_even, _, q, ρ, U => decide (U < 2 * ρ) || (decide (2 * ρ = U) && decide (q % 2 = 1))
  | .half_down, _, _, ρ, U => decide (U < 2 * ρ)

/-- The coefficient of `c * 10 ^ e` rounded to the exponent `t` in mode `m`. -/
def roundM (m : Mode) (s : Int) (c : Nat) (e t : Int) : Nat :=
  if t ≤ e then c * 10 ^ (e - t).toNat
  else c / 10 ^ (t - e).toNat +
    (if incM m s (c / 10 ^ (t - e).toNat) (c % 10 ^ (t - e).toNat) (10 ^ (t - e).toNat) then 1 else 0)

theorem incM_zero (m : Mode) (s : Int) (q U : Nat) (hU : 0 < U) : incM m s q 0 U = false := by
  cases m <;> simp [incM] <;> omega

/-- An increment happens only with a nonzero remainder. -/
theorem incM_pos (m : Mode) (s : Int) (q ρ U : Nat) (hU : 0 < U) (h : incM m s q ρ U = true) : 0 < ρ := by
  cases m <;> simp [incM] at h <;> omega

theorem incM_scale (m : Mode) (s : Int) (q ρ U K : Nat) (hK : 0 < K) :
    incM m s q (ρ * K) (U * K) = incM m s q ρ U := by
  have z : (ρ * K ≠ 0) ↔ (ρ ≠ 0) := by
    constructor
    · intro h h0; subst h0; simp at h
    · intro h; exact Nat.mul_ne_zero h (by omega)
  have le : U * K ≤ 2 * (ρ * K) ↔ U ≤ 2 * ρ := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right_iff hK
  have lt : U * K < 2 * (ρ * K) ↔ U < 2 * ρ := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right hK
  have eq : 2 * (ρ * K) = U * K ↔ 2 * ρ = U := by
    rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff hK
  cases m <;> simp only [incM, z, le, lt, eq]

theorem roundM_zero (m : Mode) (s : Int) (e t : Int) : roundM m s 0 e t = 0 := by
  unfold roundM
  split
  · simp
  · simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_add]
    rw [incM_zero m s _ _ (Nat.pos_of_ne_zero (by simp))]
    rfl

theorem roundM_le (m : Mode) (s : Int) (c : Nat) (e t : Int) (h : t ≤ e) :
    roundM m s c e t = c * 10 ^ (e - t).toNat := by
  simp [roundM, h]

theorem roundM_lt (m : Mode) (s : Int) (c : Nat) (e t : Int) (h : e < t) :
    roundM m s c e t = c / 10 ^ (t - e).toNat +
      (if incM m s (c / 10 ^ (t - e).toNat) (c % 10 ^ (t - e).toNat) (10 ^ (t - e).toNat) then 1 else 0) := by
  simp [roundM, show ¬ t ≤ e by omega]

theorem roundM_strip (m : Mode) (s : Int) (c k : Nat) (e t : Int) :
    roundM m s (c * 10 ^ k) e t = roundM m s c (e + k) t := by
  by_cases h1 : t ≤ e
  · rw [roundM_le _ _ _ _ _ h1, roundM_le _ _ _ _ _ (by omega), Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  by_cases h2 : t ≤ e + k
  · rw [roundM_lt _ _ _ _ _ (by omega), roundM_le _ _ _ _ _ h2]
    obtain ⟨D, hD⟩ : ∃ D : Nat, (t - e).toNat = D := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : Nat, (e + k - t).toNat = j := ⟨_, rfl⟩
    have hk : k = j + D := by omega
    rw [hD, hj, hk, Nat.pow_add, ← Nat.mul_assoc]
    have pos : 0 < 10 ^ D := Nat.pos_of_ne_zero (by simp)
    rw [Nat.mul_div_cancel _ pos, Nat.mul_mod_left, incM_zero _ _ _ _ pos]
    simp
  · rw [roundM_lt _ _ _ _ _ (by omega), roundM_lt _ _ _ _ _ (by omega)]
    obtain ⟨d, hd⟩ : ∃ d : Nat, (t - (e + k)).toNat = d := ⟨_, rfl⟩
    have hD : (t - e).toNat = d + k := by omega
    rw [hD, hd, Nat.pow_add]
    have pos : 0 < 10 ^ k := Nat.pos_of_ne_zero (by simp)
    rw [Nat.mul_div_mul_right _ _ pos, Nat.mul_mod_mul_right, incM_scale _ _ _ _ _ _ pos]

end DecimalLaws
