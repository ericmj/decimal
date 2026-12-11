module

public import Lynx
public import DecimalLaws.Digits
public import DecimalLaws.AnyModel
public import DecimalLaws.SqrtLoop
public import DecimalLaws.SqrtCode
public import DecimalLaws.SqrtMath
public import DecimalLaws.SqrtAnyCode

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
What `sqrt/1` passes `sqrt_context/3` in a context of precision `P`, as
arithmetic. The scaled operand has `2 * P + 1` or `2 * P + 2` digits
(`sqrtP_range`), so a root with a sticky bit has `P + 1` digits and the
operand lies strictly between its square and the square of the next integer,
at the scale of the root (`sqrtP_sticky`). A root without one squares to the
coefficient made even in exponent, at the exponent `floor(e / 2)`
(`sqrtP_exact`).
-/

namespace DecimalLaws

/-- The scaled operand has `2 * P + 1` or `2 * P + 2` digits when the shift
leaves that many. -/
theorem opN_range (c : Nat) (s : Int) (P : Nat) (hc : 1 ≤ c) (h1 : 2 * (P : Int) ≤ ndig c - 1 + 2 * s)
    (h2 : ndig c + 2 * s ≤ 2 * (P : Int) + 2) : 10 ^ (2 * P) ≤ opN c s ∧ opN c s < 10 ^ (2 * P + 2) := by
  have lo := ndig_le c hc
  have hi := ndig_lt c
  have np := ndig_pos c
  unfold opN
  by_cases hs : 0 ≤ s
  · obtain ⟨s, rfl⟩ : ∃ sn : Nat, s = sn := ⟨s.toNat, by omega⟩
    simp only [show (0 : Int) ≤ (s : Int) by omega, ite_true, Int.toNat_natCast]
    constructor
    · calc 10 ^ (2 * P) ≤ 10 ^ (ndig c - 1 + 2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 10 ^ (ndig c - 1) * 10 ^ (2 * s) := Nat.pow_add _ _ _
        _ ≤ c * 10 ^ (2 * s) := Nat.mul_le_mul_right _ lo
    · calc c * 10 ^ (2 * s) < 10 ^ ndig c * 10 ^ (2 * s) := Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by omega))
        _ = 10 ^ (ndig c + 2 * s) := (Nat.pow_add _ _ _).symm
        _ ≤ 10 ^ (2 * P + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (-s).toNat = k := ⟨_, rfl⟩
    simp only [hs, ite_false, hk]
    have pk : 0 < 10 ^ (2 * k) := Nat.pow_pos (by omega)
    constructor
    · rw [Nat.le_div_iff_mul_le pk, ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) lo
    · rw [Nat.div_lt_iff_lt_mul pk, ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))

/-- The digits of the coefficient made even in exponent. -/
theorem sqrtCoef_split (c : Nat) (e : Int) :
    ∃ r : Nat, sqrtCoef c e = c * 10 ^ r ∧ e = 2 * (e / 2) + r ∧ r ≤ 1 := by
  unfold sqrtCoef
  split
  · exact ⟨0, by simp, by omega, by omega⟩
  · exact ⟨1, by simp, by omega, by omega⟩

theorem sqrtShiftA_eq (P c : Nat) (e : Int) (hc : 1 ≤ c) :
    sqrtShiftA P c e = (P : Int) + 1 - ((ndig (sqrtCoef c e) : Int) + 1) / 2 := by
  unfold sqrtShiftA sqrtCoef
  by_cases he : e % 2 = 0
  · simp [he]
  · have h := ndig_tailA c 1 0 hc (by decide)
    simp only [Nat.pow_one, Nat.add_zero] at h
    simp only [he, ite_false, h]
    omega

theorem sqrtP_range (P c : Nat) (e : Int) (hc : 1 ≤ c) :
    10 ^ (2 * P) ≤ opN (sqrtCoef c e) (sqrtShiftA P c e) ∧
      opN (sqrtCoef c e) (sqrtShiftA P c e) < 10 ^ (2 * P + 2) := by
  obtain ⟨r, hr, -, -⟩ := sqrtCoef_split c e
  have c1 : 1 ≤ sqrtCoef c e := by rw [hr]; exact Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hs := sqrtShiftA_eq P c e hc
  exact opN_range _ _ P c1 (by omega) (by omega)

/-- The operand `c * 10 ^ e` lies strictly between the squares of `R` and
`R + 1` at the exponent `E`: scaled by `10 ^ a` against `10 ^ b`, it is `M`,
the square of `R * 10 ^ j` and of `(R + 1) * 10 ^ j` at `E - j`. -/
def Bracket (R : Nat) (E : Int) (c : Nat) (e : Int) : Prop :=
  ∃ a b j M : Nat, c * 10 ^ a = M * 10 ^ b ∧ e + b = 2 * (E - j) + a ∧ R * R * 100 ^ j < M ∧
    M < (R + 1) * (R + 1) * 100 ^ j

theorem sqrtP_sticky (P c : Nat) (e : Int) (hc : 1 ≤ c) (h : (sqrtPreP P c e).2.2 = true) :
    ndig (sqrtPreP P c e).1 = P + 1 ∧
      (sqrtPreP P c e).2.1 = e / 2 - sqrtShiftA P c e ∧
      Bracket (sqrtPreP P c e).1 (sqrtPreP P c e).2.1 c e := by
  obtain ⟨lo, hi⟩ := sqrtP_range P c e hc
  obtain ⟨r, hr, her, hr1⟩ := sqrtCoef_split c e
  unfold sqrtPreP sqrtPreA at h ⊢
  generalize sqrtShiftA P c e = s at *
  generalize hcc : sqrtCoef c e = c' at *
  generalize hn : opN c' s = n at *
  have R1 := Nat.sqrt_le n
  have R2 := Nat.lt_succ_sqrt n
  by_cases ex : opX c' s = true ∧ Nat.sqrt n * Nat.sqrt n = n
  · simp [ex] at h
  simp only [ex, ite_false] at h ⊢
  have dlo : 10 ^ P ≤ Nat.sqrt n := by
    apply sqrt_le_of_sq
    rw [← Nat.pow_add, show P + P = 2 * P by omega]
    exact lo
  have dhi : Nat.sqrt n < 10 ^ (P + 1) := by
    apply sqrt_lt_of_lt_sq
    rw [← Nat.pow_add, show P + 1 + (P + 1) = 2 * P + 2 by omega]
    exact hi
  refine ⟨ndig_eq _ _ (Nat.le_trans (Nat.one_le_pow _ _ (by omega)) dlo) (by simpa using dlo) dhi, trivial, ?_⟩
  by_cases hs : 0 ≤ s
  · obtain ⟨s, rfl⟩ : ∃ sn : Nat, s = sn := ⟨s.toNat, by omega⟩
    rw [opN_nat] at hn
    have hx : opX c' s = true := opX_nat c' s
    have ne : Nat.sqrt n * Nat.sqrt n ≠ n := fun h' => ex ⟨hx, h'⟩
    refine ⟨2 * s + r, 0, 0, n, ?_, by push_cast; omega, by simp; omega, by simpa using R2⟩
    rw [← hn, hr, Nat.pow_add, Nat.pow_zero, Nat.mul_one]
    grind
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (-s).toNat = k := ⟨_, rfl⟩
    have hn' : c' / 10 ^ (2 * k) = n := by rw [← hn]; simp [opN, hs, hk]
    have hx : opX c' s = decide (c' % 10 ^ (2 * k) = 0) := by simp [opX, hs, hk]
    have p100 : 100 ^ k = 10 ^ (2 * k) := by rw [Nat.pow_mul]
    have pk : 0 < 10 ^ (2 * k) := Nat.pow_pos (by omega)
    have dm := Nat.div_add_mod c' (10 ^ (2 * k))
    have ml := Nat.mod_lt c' pk
    rw [hn'] at dm
    refine ⟨r, 0, k, c', by rw [hr]; simp, by push_cast; omega, ?_, ?_⟩
    · rw [p100]
      have a1 : Nat.sqrt n * Nat.sqrt n * 10 ^ (2 * k) ≤ n * 10 ^ (2 * k) := Nat.mul_le_mul_right _ R1
      apply Nat.lt_of_le_of_ne (by rw [Nat.mul_comm n] at a1; omega)
      intro heq
      apply ex
      have m0 : c' % 10 ^ (2 * k) = 0 := by rw [Nat.mul_comm n] at a1; grind
      refine ⟨by rw [hx]; simp [m0], ?_⟩
      apply Nat.eq_of_mul_eq_mul_right pk
      rw [heq]; grind
    · rw [p100]
      have a2 : (n + 1) * 10 ^ (2 * k) ≤ (Nat.sqrt n + 1) * (Nat.sqrt n + 1) * 10 ^ (2 * k) :=
        Nat.mul_le_mul_right _ R2
      grind

theorem sqrtP_exact (P c : Nat) (e : Int) (h : (sqrtPreP P c e).2.2 = false) :
    (sqrtPreP P c e).2.1 = e / 2 ∧ (sqrtPreP P c e).1 * (sqrtPreP P c e).1 = sqrtCoef c e := by
  unfold sqrtPreP sqrtPreA at h ⊢
  generalize sqrtShiftA P c e = s at *
  generalize sqrtCoef c e = c' at *
  generalize hn : opN c' s = n at *
  by_cases ex : opX c' s = true ∧ Nat.sqrt n * Nat.sqrt n = n
  · simp only [ex, and_self, ite_true] at h ⊢
    refine ⟨trivial, ?_⟩
    obtain ⟨hx, sq⟩ := ex
    unfold unshift
    by_cases hs : 0 ≤ s
    · obtain ⟨s, rfl⟩ : ∃ sn : Nat, s = sn := ⟨s.toNat, by omega⟩
      rw [opN_nat] at hn
      simp only [show (0 : Int) ≤ (s : Int) by omega, ite_true, Int.toNat_natCast]
      exact (exact_root c' s (Nat.sqrt n) (by rw [sq, hn])).1
    · obtain ⟨k, hk⟩ : ∃ k : Nat, (-s).toNat = k := ⟨_, rfl⟩
      have hn' : c' / 10 ^ (2 * k) = n := by rw [← hn]; simp [opN, hs, hk]
      have m0 : c' % 10 ^ (2 * k) = 0 := by simpa [opX, hs, hk] using hx
      simp only [hs, ite_false, hk]
      have dm := Nat.div_add_mod c' (10 ^ (2 * k))
      rw [hn', m0, Nat.add_zero] at dm
      rw [← dm, ← sq, show 2 * k = k + k by omega, Nat.pow_add]
      grind
  · simp [ex] at h

end DecimalLaws
