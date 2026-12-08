module

public import Lynx
public import DecimalLaws.Common
public import DecimalLaws.Digits

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
The rounding of the laws' `rounded/1` as arithmetic on naturals: `rnd s c e`
rounds the coefficient `c` to 34 digits half up and keeps a carry to `10 ^ 34`
at 34 digits one exponent up. Digits appended below a coefficient of at least
34 digits, all zero or (from 35 digits) anything below the digits rounding
drops, don't change the result (`rnd_tail`).
-/

namespace DecimalLaws

/-- The coefficient `c` with its last `d` digits rounded off half up. -/
def rq (c d : Nat) : Nat := c / 10 ^ d + if 10 ^ d ≤ 2 * (c % 10 ^ d) then 1 else 0

/-- `c` at exponent `e` with its last `d` digits rounded off, a carry to `10 ^ 34`
kept at 34 digits. -/
def rndAt (s : Int) (c d : Nat) (e : Int) : Int × Nat × Int :=
  if rq c d = 10 ^ 34 then (s, 10 ^ 33, e + d + 1) else (s, rq c d, e + d)

/-- The decimal `rounded/1` gives for sign `s`, coefficient `c` and exponent `e`. -/
def rnd (s : Int) (c : Nat) (e : Int) : Int × Nat × Int :=
  if 34 < ndig c then rndAt s c (ndig c - 34) e else (s, c, e)

theorem pow_pos10 (k : Nat) : 0 < 10 ^ k := Nat.pos_of_ne_zero (by simp)

/-- The guard digit decides half up rounding the same as the dropped part. -/
theorem guard_iff (c d : Nat) (hd : 1 ≤ d) :
    5 ≤ c % 10 ^ d / 10 ^ (d - 1) ↔ 10 ^ d ≤ 2 * (c % 10 ^ d) := by
  have p := pow_pos10 (d - 1)
  have e : 10 ^ d = 10 ^ (d - 1) * 10 := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [Nat.le_div_iff_mul_le p, e]
  omega

theorem ndig_tail (A m t : Nat) (A1 : 1 ≤ A) (ht : t < 10 ^ m) : ndig (A * 10 ^ m + t) = ndig A + m := by
  have lo := ndig_le A A1
  have hi := ndig_lt A
  have one := ndig_pos A
  have pm := pow_pos10 m
  apply ndig_eq
  · exact Nat.le_trans (Nat.le_trans A1 (Nat.le_mul_of_pos_right _ pm)) (Nat.le_add_right _ _)
  · have : ndig A + m - 1 = (ndig A - 1) + m := by omega
    rw [this, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lo) (Nat.le_add_right _ _)
  · rw [Nat.pow_add]
    have : (A + 1) * 10 ^ m ≤ 10 ^ ndig A * 10 ^ m := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem half_tail (a t P M : Nat) (hP : P % 2 = 0) (ht : t < M) :
    P * M ≤ 2 * (t + M * a) ↔ P ≤ 2 * a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have h2 : 2 * a + 2 ≤ P := by omega
    have h3 : (2 * a + 2) * M ≤ P * M := Nat.mul_le_mul_right _ h2
    have h4 : (2 * a + 2) * M = 2 * (M * a) + 2 * M := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm a M]
    omega
  · intro h
    have h3 : P * M ≤ 2 * a * M := Nat.mul_le_mul_right _ h
    have h4 : 2 * a * M = 2 * (M * a) := by rw [Nat.mul_assoc, Nat.mul_comm a M]
    omega

theorem rq_tail (A m t d : Nat) (hd : 1 ≤ d) (ht : t < 10 ^ m) : rq (A * 10 ^ m + t) (d + m) = rq A d := by
  have pm := pow_pos10 m
  have pd := pow_pos10 d
  have q : (A * 10 ^ m + t) / 10 ^ m = A := by
    rw [Nat.mul_comm, Nat.mul_add_div pm, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hmul : 10 ^ (d + m) = 10 ^ m * 10 ^ d := by rw [Nat.pow_add, Nat.mul_comm]
  have hdiv : (A * 10 ^ m + t) / 10 ^ (d + m) = A / 10 ^ d := by
    rw [hmul, ← Nat.div_div_eq_div_mul, q]
  have hmod : (A * 10 ^ m + t) % 10 ^ (d + m) = t + 10 ^ m * (A % 10 ^ d) := by
    rw [hmul, Nat.mod_mul, q]
    congr 1
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have even : 10 ^ d % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.pow_succ]; omega
  have ht' := half_tail (A % 10 ^ d) t (10 ^ d) (10 ^ m) even ht
  unfold rq
  rw [hdiv, hmod, Nat.pow_add]
  simp only [ht']

theorem rnd_tail (s : Int) (A m t : Nat) (e : Int) (A1 : 1 ≤ A) (hA : 34 ≤ ndig A) (ht : t < 10 ^ m)
    (h35 : t ≠ 0 → 35 ≤ ndig A) : rnd s (A * 10 ^ m + t) (e - m) = rnd s A e := by
  have nX := ndig_tail A m t A1 ht
  unfold rnd
  rw [nX]
  by_cases h34 : ndig A = 34
  · have t0 : t = 0 := Classical.byContradiction fun h => by have := h35 h; omega
    subst t0
    have lt : A < 10 ^ 34 := h34 ▸ ndig_lt A
    by_cases m0 : m = 0
    · subst m0; simp
    · have l : 34 < ndig A + m := by omega
      have r : ¬ 34 < ndig A := by omega
      rw [ite_t l, ite_f r]
      have pm := pow_pos10 m
      have rqA : rq (A * 10 ^ m + 0) (ndig A + m - 34) = A := by
        rw [h34, Nat.add_sub_cancel_left, Nat.add_zero]
        unfold rq
        rw [Nat.mul_div_cancel _ pm, Nat.mul_mod_left]
        have : ¬ 10 ^ m ≤ 2 * 0 := by omega
        simp [this]
      have ne : A ≠ 10 ^ 34 := by omega
      unfold rndAt
      rw [rqA, ite_f ne, h34, Nat.add_sub_cancel_left]
      simp
  · have l : 34 < ndig A + m := by omega
    have r : 34 < ndig A := by omega
    simp only [l, r, ite_true]
    have hd : ndig A + m - 34 = (ndig A - 34) + m := by omega
    rw [hd]
    unfold rndAt
    rw [rq_tail A m t _ (by omega) ht]
    have ex : e - m + ((ndig A - 34 + m : Nat) : Int) = e + (ndig A - 34 : Nat) := by push_cast; omega
    rw [ex]

/-- A carry to `10 ^ 34` leaves `10 ^ 33 - 1` above the next digit, which is 9. -/
theorem rq_carry (c d : Nat) (hc : c < 10 ^ (d + 34)) (h : rq c d = 10 ^ 34) :
    c / 10 ^ (d + 1) = 10 ^ 33 - 1 ∧ 5 ≤ c % 10 ^ (d + 1) / 10 ^ d := by
  have pd := pow_pos10 d
  have lt : c / 10 ^ d < 10 ^ 34 := by
    rw [Nat.div_lt_iff_lt_mul pd, ← Nat.pow_add, Nat.add_comm]; exact hc
  unfold rq at h
  have q : c / 10 ^ d = 10 ^ 34 - 1 := by split at h <;> omega
  constructor
  · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, q]
    try decide
  · rw [Nat.pow_succ, Nat.mod_mul_right_div_self, q]
    try decide

end DecimalLaws
