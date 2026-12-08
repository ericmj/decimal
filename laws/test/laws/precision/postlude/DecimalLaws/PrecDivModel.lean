module

public import Lynx
public import DecimalLaws.AnyModel

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
A quotient rounded to `P` digits as arithmetic on naturals: `divF` rounds the
integer quotient `N` of a division by `B` with remainder `R`, the dropped
digits of `N` and the remainder deciding the increment, as `divided_to/4`
does. Scaling the dividend by ten, or both operands by the same power of ten,
gives the same result (`divQ_scale`, `divQ_common`), so every scaling of a
division that keeps at least `P` quotient digits rounds to the same decimal,
and `precision/5` rounding the quotient with a sticky bit for the remainder
is that rounding too (`rndC_divF`).
-/

namespace DecimalLaws

/-- The rounded coefficient `kept + inc` at `d` dropped digits from exponent `E`,
a carry to `10 ^ P` kept at `P` digits one exponent up. -/
def finQ (P : Nat) (s : Int) (q : Nat) (E : Int) (d : Nat) : Int × Nat × Int :=
  if q = 10 ^ P then (s, q / 10, E + d + 1) else (s, q, E + d)

/-- The quotient `N` with remainder `R` of a division by `B`, at exponent `E`,
rounded to `P` digits with mode `m`. -/
def divF (P : Nat) (m : Mode) (s : Int) (N R B : Nat) (E : Int) : Int × Nat × Int :=
  finQ P s (N / 10 ^ (ndig N - P) +
    if incL m s (N / 10 ^ (ndig N - P)) (N % 10 ^ (ndig N - P) * B + R) (10 ^ (ndig N - P) * B) then 1 else 0)
    E (ndig N - P)

/-- `A / B` at exponent `E` rounded to `P` digits with mode `m`. -/
def divQ (P : Nat) (m : Mode) (s : Int) (A B : Nat) (E : Int) : Int × Nat × Int :=
  divF P m s (A / B) (A % B) B E

theorem mul_lt_mul_iff_right {a b t : Nat} (ht : 0 < t) : a * t < b * t ↔ a < b :=
  ⟨fun h => Nat.lt_of_mul_lt_mul_right h, fun h => Nat.mul_lt_mul_of_pos_right h ht⟩

theorem mul_le_mul_iff_right {a b t : Nat} (ht : 0 < t) : a * t ≤ b * t ↔ a ≤ b := by
  constructor
  · intro h; apply Classical.byContradiction; intro n
    have := (mul_lt_mul_iff_right ht).mpr (show b < a by omega); omega
  · intro h; exact Nat.mul_le_mul_right _ h

theorem mul_eq_mul_iff_right {a b t : Nat} (ht : 0 < t) : a * t = b * t ↔ a = b :=
  ⟨fun h => Nat.eq_of_mul_eq_mul_right ht h, fun h => by rw [h]⟩

/-- The increment decision reads the dropped part only as a fraction of the unit. -/
theorem incL_scale (m : Mode) (s : Int) (k r u t : Nat) (ht : 0 < t) :
    incL m s k (r * t) (u * t) = incL m s k r u := by
  have h0 : (0 < r * t) = (0 < r) := by
    apply propext; exact Nat.mul_pos_iff_of_pos_right ht
  have h1 : (u * t ≤ 2 * (r * t)) = (u ≤ 2 * r) := by
    apply propext; rw [← Nat.mul_assoc]; exact mul_le_mul_iff_right ht
  have h2 : (u * t < 2 * (r * t)) = (u < 2 * r) := by
    apply propext; rw [← Nat.mul_assoc]; exact mul_lt_mul_iff_right ht
  have h3 : (2 * (r * t) = u * t) = (2 * r = u) := by
    apply propext; rw [← Nat.mul_assoc]; exact mul_eq_mul_iff_right ht
  cases m <;> simp only [incL, h0, h1, h2, h3]

theorem finQ_shift (P : Nat) (s : Int) (q : Nat) (E : Int) (d : Nat) :
    finQ P s q (E - 1) (d + 1) = finQ P s q E d := by
  unfold finQ
  have : E - 1 + ((d + 1 : Nat) : Int) = E + (d : Int) := by push_cast; omega
  rw [this]

theorem div_mod_of {n q r B : Nat} (hB : 0 < B) (h : n = q * B + r) (hr : r < B) : n / B = q ∧ n % B = r :=
  (Nat.div_mod_unique hB).mpr ⟨by rw [h, Nat.mul_comm]; omega, hr⟩

/-- A quotient digit `δ` more, with the remainder `R'` it leaves, rounds the same. -/
theorem divF_scale (P : Nat) (m : Mode) (s : Int) (N R B δ R' : Nat) (E : Int) (hδ : δ < 10)
    (h : δ * B + R' = 10 * R) (hN : 1 ≤ N) (hP : P ≤ ndig N) :
    divF P m s (N * 10 + δ) R' B (E - 1) = divF P m s N R B E := by
  unfold divF
  have nd : ndig (N * 10 + δ) = ndig N + 1 := by
    have := ndig_tailA N 1 δ hN (by simpa using hδ); simpa using this
  rw [nd]
  obtain ⟨d, hd⟩ : ∃ d, ndig N - P = d := ⟨_, rfl⟩
  rw [show ndig N + 1 - P = d + 1 by omega, hd]
  have X0 := pow10_posA d
  have p1 : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [Nat.pow_succ']
  have kept : (N * 10 + δ) / 10 ^ (d + 1) = N / 10 ^ d := by
    rw [p1, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  have hm := Nat.div_add_mod N (10 ^ d)
  have hlt := Nat.mod_lt N X0
  have md : (N * 10 + δ) % 10 ^ (d + 1) = N % 10 ^ d * 10 + δ := by
    rw [p1]
    refine (div_mod_of (q := N / 10 ^ d) (by omega) ?_ ?_).2
    · generalize 10 ^ d = X at *
      generalize N / X = q at *
      generalize N % X = r at *
      subst hm
      grind
    · generalize 10 ^ d = X at *
      generalize N % X = r at *
      omega
  have part : (N % 10 ^ d * 10 + δ) * B + R' = (N % 10 ^ d * B + R) * 10 := by
    generalize N % 10 ^ d = r
    grind
  have whole : 10 ^ (d + 1) * B = 10 ^ d * B * 10 := by rw [p1]; grind
  rw [kept, md, part, whole, incL_scale _ _ _ _ _ _ (by omega), finQ_shift]

/-- Scaling the dividend by ten adds a quotient digit, which a rounding to `P`
digits drops with the same result. -/
theorem divQ_scale (P : Nat) (m : Mode) (s : Int) (A B : Nat) (E : Int) (hB : 0 < B) (hN : 1 ≤ A / B)
    (hP : P ≤ ndig (A / B)) : divQ P m s (A * 10) B (E - 1) = divQ P m s A B E := by
  unfold divQ
  have hA := Nat.div_add_mod A B
  have hR := Nat.mod_lt A hB
  have h10 := Nat.div_add_mod (10 * (A % B)) B
  have hR' := Nat.mod_lt (10 * (A % B)) hB
  have hδ : 10 * (A % B) / B < 10 := by
    rw [Nat.div_lt_iff_lt_mul hB]; omega
  obtain ⟨q1, q2⟩ := div_mod_of (n := A * 10) (q := A / B * 10 + 10 * (A % B) / B)
    (r := 10 * (A % B) % B) hB (by
      generalize A / B = q at *
      generalize A % B = r at *
      generalize 10 * r / B = δ at *
      generalize 10 * r % B = r' at *
      subst hA
      grind) hR'
  rw [q1, q2]
  exact divF_scale P m s _ _ B _ _ E hδ (by grind) hN hP

/-- Scaling both operands by the same power of ten rounds the same. -/
theorem divQ_common (P : Nat) (m : Mode) (s : Int) (A B : Nat) (E : Int) (t : Nat) :
    divQ P m s (A * 10 ^ t) (B * 10 ^ t) E = divQ P m s A B E := by
  have pt := pow10_posA t
  unfold divQ divF
  rw [Nat.mul_div_mul_right _ _ pt, Nat.mul_mod_mul_right]
  have part : ∀ x : Nat, x * (B * 10 ^ t) + A % B * 10 ^ t = (x * B + A % B) * 10 ^ t := by intro x; grind
  have whole : ∀ x : Nat, x * (B * 10 ^ t) = x * B * 10 ^ t := by intro x; grind
  rw [part, whole, incL_scale _ _ _ _ _ _ pt]

theorem ndig_mono {a b : Nat} (h : a ≤ b) : ndig a ≤ ndig b :=
  ndig_le_of_lt a (ndig b) (ndig_pos b) (Nat.lt_of_le_of_lt h (ndig_lt b))

/-- Scaling the dividend by any power of ten rounds the same, once the quotient
has `P` digits. -/
theorem divQ_iter (P : Nat) (m : Mode) (s : Int) (A B : Nat) (E : Int) (hB : 0 < B) (hN : 1 ≤ A / B)
    (hP : P ≤ ndig (A / B)) (k : Nat) : divQ P m s (A * 10 ^ k) B (E - k) = divQ P m s A B E := by
  induction k with
  | zero => simp
  | succ k ih =>
    have mono : A / B ≤ A * 10 ^ k / B :=
      Nat.div_le_div_right (Nat.le_mul_of_pos_right _ (pow10_posA k))
    rw [← ih, show A * 10 ^ (k + 1) = A * 10 ^ k * 10 by rw [Nat.pow_succ, Nat.mul_assoc],
      show E - ((k + 1 : Nat) : Int) = E - k - 1 by push_cast; omega]
    exact divQ_scale P m s _ B _ hB (by omega) (Nat.le_trans hP (ndig_mono mono))

/-- `precision/5` rounding the quotient with a sticky bit for a nonzero
remainder rounds the division. -/
theorem rndC_divF (P : Nat) (m : Mode) (s : Int) (N R B : Nat) (E : Int) (hR : R < B) (hc : P < ndig N) :
    rndC P m s N E (decide (R ≠ 0)) = divF P m s N R B E := by
  unfold rndC qC divF finQ
  obtain ⟨d, hd⟩ : ∃ d, ndig N - P = d + 1 := ⟨ndig N - P - 1, by omega⟩
  rw [hd, Nat.add_sub_cancel]
  have pd := pow10_posA d
  have split : N % 10 ^ (d + 1) = N % 10 ^ (d + 1) / 10 ^ d * 10 ^ d + N % 10 ^ d := by
    have := Nat.div_add_mod (N % 10 ^ (d + 1)) (10 ^ d)
    rw [Nat.pow_succ, Nat.mod_mul_right_mod] at this
    rw [Nat.pow_succ]
    rw [Nat.mul_comm] at this
    omega
  have g10 : N % 10 ^ (d + 1) / 10 ^ d < 10 := by
    rw [Nat.div_lt_iff_lt_mul pd, ← Nat.pow_succ']; exact Nat.mod_lt _ (pow10_posA _)
  have r_lt : N % 10 ^ d * B + R < 10 ^ d * B := by
    have := Nat.mod_lt N pd
    have : (N % 10 ^ d + 1) * B ≤ 10 ^ d * B := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have rz : (decide (R ≠ 0) || decide (N % 10 ^ d ≠ 0)) = decide (N % 10 ^ d * B + R ≠ 0) := by
    have B0 : 0 < B := by omega
    by_cases h1 : R = 0 <;> by_cases h2 : N % 10 ^ d = 0 <;> simp [h1, h2]
    exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.pos_of_ne_zero h2) B0)
  have inc := incC_eq m s (N / 10 ^ (d + 1)) (N % 10 ^ (d + 1) / 10 ^ d) _ _ g10 r_lt
  have part : N % 10 ^ (d + 1) * B + R =
      N % 10 ^ (d + 1) / 10 ^ d * (10 ^ d * B) + (N % 10 ^ d * B + R) := by
    conv => lhs; rw [split]
    generalize N % 10 ^ (d + 1) / 10 ^ d = g
    grind
  have unit : 10 ^ (d + 1) * B = 10 * (10 ^ d * B) := by rw [Nat.pow_succ']; grind
  rw [rz, inc, ← part, ← unit]

end DecimalLaws
