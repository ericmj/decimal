module

public import Lynx
public import DecimalLaws.FloatBase
public import DecimalLaws.FloatFast

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)

namespace DecimalLaws

theorem rm_fulp_pos (v : FiniteFloat) : 0 < fulp v := Rat.zpow_pos (by decide)

theorem rm_two_zpow_le (a b : Int) (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, b = a + k := ⟨(b - a).toNat, by omega⟩
  rw [Rat.zpow_add (by decide), Rat.zpow_natCast]
  have one : (1 : Rat) ≤ (2 : Rat) ^ k := by exact_mod_cast (Nat.one_le_two_pow (n := k))
  have := Rat.mul_le_mul_of_nonneg_left one (Rat.zpow_nonneg (a := 2) (n := a) (by decide))
  rw [Rat.mul_one] at this
  exact this

/-- A value `m` is strictly nearer to `X` than a smaller value `w` when `X` lies above their
midpoint. -/
theorem rm_closer (X m w : Rat) (hw : w < m) (hs : m + w < 2 * X) :
    (m - X) * (m - X) < (w - X) * (w - X) := by
  have key : (w - X) * (w - X) - (m - X) * (m - X) = (m - w) * (2 * X - m - w) := by grind
  have : 0 < (m - w) * (2 * X - m - w) := Rat.mul_pos (by grind) (by grind)
  grind

theorem rm_fmant_ge (v : FiniteFloat) : (4503599627370496 : Rat) ≤ (fmant v : Rat) := by
  have : 4503599627370496 ≤ fmant v := by simp only [fmant]; omega
  exact_mod_cast this

theorem rm_fmant_le (v : FiniteFloat) : (fmant v : Rat) ≤ 9007199254740991 := by
  have : fmant v ≤ 9007199254740991 := by have := v.fraction.isLt; simp only [fmant]; omega
  exact_mod_cast this

/-- The midpoint below a normal float is at most half a unit below it. -/
theorem rm_lo (X : Rat) (v : FiniteFloat) (h : Mid X v) :
    ((fmant v : Rat) - 1 / 2) * fulp v < X ∨
      (((fmant v : Rat) - 1 / 2) * fulp v = X ∧ fmant v % 2 = 0) := by
  obtain ⟨-, hl, -⟩ := h
  have u0 := rm_fulp_pos v
  have m1 : 1 ≤ fmant v := by simp only [fmant]; omega
  unfold flo at hl
  split at hl
  · have f : ((4 * fmant v - 1 : Nat) : Rat) + 1 = 4 * (fmant v : Rat) := by
      have : 4 * fmant v - 1 + 1 = 4 * fmant v := by omega
      exact_mod_cast this
    generalize ((4 * fmant v - 1 : Nat) : Rat) = d at *
    generalize (fmant v : Rat) = m at *
    generalize fulp v = u at *
    have e : d / 4 * u = (m - 1 / 2) * u + u / 4 := by grind
    rw [e] at hl
    left
    rcases hl with hl | ⟨hl, -⟩ <;> grind
  · have f : ((2 * fmant v - 1 : Nat) : Rat) + 1 = 2 * (fmant v : Rat) := by
      have : 2 * fmant v - 1 + 1 = 2 * fmant v := by omega
      exact_mod_cast this
    generalize ((2 * fmant v - 1 : Nat) : Rat) = d at *
    generalize (fmant v : Rat) = m at *
    generalize fulp v = u at *
    have e : d / 2 * u = (m - 1 / 2) * u := by grind
    rw [e] at hl
    exact hl

/-- The midpoint above a normal float is half a unit above it. -/
theorem rm_hi (X : Rat) (v : FiniteFloat) (h : Mid X v) :
    X < ((fmant v : Rat) + 1 / 2) * fulp v ∨
      (X = ((fmant v : Rat) + 1 / 2) * fulp v ∧ fmant v % 2 = 0) := by
  obtain ⟨-, -, hh⟩ := h
  have f : ((2 * fmant v + 1 : Nat) : Rat) = 2 * (fmant v : Rat) + 1 := by
    simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  simp only [fhi, f] at hh
  generalize (fmant v : Rat) = m at *
  generalize fulp v = u at *
  have e : (2 * m + 1) / 2 * u = (m + 1 / 2) * u := by grind
  rw [e] at hh
  exact hh

/-- Above the smallest normal binade the midpoint below is at least a quarter unit below
the binade. -/
theorem rm_lo2 (X : Rat) (v : FiniteFloat) (h : Mid X v) (e1 : 1 < v.exponent.val) :
    (4503599627370496 - 1 / 4) * fulp v ≤ X := by
  have u0 := rm_fulp_pos v
  by_cases f0 : v.fraction.val = 0
  · obtain ⟨-, hl, -⟩ := h
    have q : flo v = (4503599627370496 - 1 / 4) * fulp v := by
      have : 4 * fmant v - 1 = 18014398509481983 := by simp only [fmant, f0]
      simp only [flo, f0, e1, and_self, ite_true, this]
      generalize fulp v = u
      grind
    rw [q] at hl
    rcases hl with hl | ⟨hl, -⟩
    · exact Rat.le_of_lt hl
    · rw [hl]; exact Rat.le_refl
  · have m : (4503599627370497 : Rat) ≤ (fmant v : Rat) := by
      have : 4503599627370497 ≤ fmant v := by simp only [fmant]; omega
      exact_mod_cast this
    have := Rat.mul_le_mul_of_nonneg_right m (Rat.le_of_lt u0)
    have lo := rm_lo X v h
    generalize (fmant v : Rat) = M at *
    generalize fulp v = u at *
    rcases lo with lo | ⟨lo, -⟩ <;> grind

theorem rt_normal (X : Rat) (w : FiniteFloat) (hX : (2 ^ 53 - 1 : Rat) * 2 ^ (-1075 : Int) < X)
    (h : FiniteFloat.Nearest X w) : w.exponent.val ≠ 0 := by
  intro e0
  have t0 : (0 : Rat) < 2 ^ (-1074 : Int) := Rat.zpow_pos (by decide)
  have small : w.toRat ≤ 4503599627370495 * 2 ^ (-1074 : Int) := by
    cases hn : w.negative
    · rw [fp_toRat w hn, fp_mag_sub w e0]
      have : (w.fraction.val : Rat) ≤ 4503599627370495 := by
        have : w.fraction.val ≤ 4503599627370495 := by have := w.fraction.isLt; omega
        exact_mod_cast this
      exact Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt t0)
    · have m0 := fp_mag_nonneg w
      simp only [FiniteFloat.toRat, hn, ite_true]
      have : (0 : Rat) ≤ 4503599627370495 * 2 ^ (-1074 : Int) := Rat.mul_nonneg (by decide) (Rat.le_of_lt t0)
      grind
  have near := (h ⟨false, 1, 0⟩).1
  rw [fp_min_normal] at near
  have k1 : (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) + 4503599627370495 * 2 ^ (-1074 : Int) =
      2 * ((2 ^ 53 - 1 : Rat) * 2 ^ (-1075 : Int)) := by decide +kernel
  have k2 : (4503599627370495 : Rat) * 2 ^ (-1074 : Int) < 2 ^ 52 * 2 ^ (-1074 : Int) := by decide +kernel
  generalize (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) = m at *
  generalize (4503599627370495 : Rat) * 2 ^ (-1074 : Int) = s at *
  generalize (2 ^ 53 - 1 : Rat) * 2 ^ (-1075 : Int) = c at *
  have := rm_closer X m w.toRat (by grind) (by grind)
  exact absurd near (Rat.not_le.mpr this)

theorem rt_mid (X : Rat) (w : FiniteFloat) (h0 : 0 ≤ X) (hX : X < 2 ^ 1024 - 2 ^ 970)
    (normal : w.exponent.val ≠ 0) (h : FiniteFloat.Nearest X w) : w.negative = false ∧ Mid X w := by
  have u0 : (0 : Rat) < fulp w := rm_fulp_pos w
  have M52 := rm_fmant_ge w
  have hm : w.magnitude = (fmant w : Rat) * fulp w := fp_mag w normal
  have hn : w.negative = false := by
    cases hn : w.negative
    · rfl
    · have neg : w.toRat < 0 := by
        have : 0 < (fmant w : Rat) * fulp w := Rat.mul_pos (Std.lt_of_lt_of_le (by decide) M52) u0
        simp only [FiniteFloat.toRat, hn, ite_true, hm]
        grind
      have z := (h ⟨false, 0, 0⟩).1
      rw [FiniteFloat.toRat_zero] at z
      exact absurd z (Rat.not_le.mpr (fp_closer X 0 w.toRat neg h0))
  have he := normal
  have hv : w.toRat = (fmant w : Rat) * fulp w := by rw [fp_toRat w hn, hm]
  have hF := w.fraction.isLt
  have hE := w.exponent.isLt
  have even : (w.fraction.val % 2 = 0) → fmant w % 2 = 0 := by
    intro h; simp only [fmant]; omega
  have lower : ∃ v : FiniteFloat, v.toRat < w.toRat ∧ flo w = (w.toRat + v.toRat) / 2 := by
    by_cases hF0 : w.fraction.val = 0
    · by_cases hE1 : 1 < w.exponent.val
      · let v : FiniteFloat := ⟨false, ⟨w.exponent.val - 1, by omega⟩, ⟨2 ^ 52 - 1, by decide⟩⟩
        have f1 : 2 * fmant v + 1 = 4 * fmant w - 1 := by simp only [v, fmant]; omega
        have f2 : fulp w = fulp v * 2 := by
          simp only [v, fulp]
          rw [← Rat.zpow_add_one (by decide)]
          congr 1
          omega
        have f3 : ((4 * fmant w - 1 : Nat) : Rat) = 2 * (fmant v : Rat) + 1 := by
          rw [← f1]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
        have f4 : (fmant w : Rat) * 2 = (fmant v : Rat) + 1 := by
          have : fmant w * 2 = fmant v + 1 := by simp only [v, fmant, hF0]
          exact_mod_cast this
        have b0 : 0 < fulp v := Rat.zpow_pos (by decide)
        refine ⟨v, ?_, ?_⟩
        · rw [hv, fp_toRat v rfl, fp_mag v (by simp only [v]; omega), f2]
          generalize (fmant v : Rat) = a at *
          generalize (fmant w : Rat) = m at *
          generalize fulp v = b at *
          have : b * a < b * (a + 1) := Rat.mul_lt_mul_of_pos_left (by grind) b0
          have e : m * (b * 2) = (m * 2) * b := by grind
          rw [e, f4]
          grind
        · rw [hv, fp_toRat v rfl, fp_mag v (by simp only [v]; omega)]
          simp only [flo, hF0, hE1, and_self, ite_true, f3, f2]
          generalize (fmant v : Rat) = a at *
          generalize (fmant w : Rat) = m at *
          generalize fulp v = b at *
          have e : m * (b * 2) = (m * 2) * b := by grind
          rw [e, f4]
          grind
      · have e1 : w.exponent.val = 1 := by omega
        let v : FiniteFloat := ⟨false, ⟨0, by decide⟩, ⟨2 ^ 52 - 1, by decide⟩⟩
        have f1 : fulp w = 2 ^ (-1074 : Int) := by simp only [fulp, e1]; rfl
        have f2 : ((2 ^ 52 - 1 : Nat) : Rat) + 1 = fmant w := by
          have : 2 ^ 52 - 1 + 1 = fmant w := by simp only [fmant, hF0]
          exact_mod_cast this
        have f3 : ((2 * fmant w - 1 : Nat) : Rat) + 1 = 2 * (fmant w : Rat) := by
          have : 2 * fmant w - 1 + 1 = 2 * fmant w := by simp only [fmant]; omega
          exact_mod_cast this
        have vv : v.toRat = ((fmant w : Rat) - 1) * fulp w := by
          rw [fp_toRat v rfl, fp_mag_sub v rfl, f1]
          show ((2 ^ 52 - 1 : Nat) : Rat) * _ = _
          rw [← f2]
          grind
        refine ⟨v, ?_, ?_⟩
        · rw [hv, vv]; exact Rat.mul_lt_mul_of_pos_right (by grind) u0
        · rw [hv, vv]
          simp only [flo, hF0, show ¬ 1 < w.exponent.val by omega, and_false, ite_false]
          generalize ((2 * fmant w - 1 : Nat) : Rat) = d at *
          generalize (fmant w : Rat) = m at *
          generalize fulp w = b at *
          grind
    · let v : FiniteFloat := ⟨false, w.exponent, ⟨w.fraction.val - 1, by omega⟩⟩
      have f1 : (fmant v : Rat) + 1 = fmant w := by
        have : fmant v + 1 = fmant w := by simp only [v, fmant]; omega
        exact_mod_cast this
      have f3 : ((2 * fmant w - 1 : Nat) : Rat) + 1 = 2 * (fmant w : Rat) := by
        have : 2 * fmant w - 1 + 1 = 2 * fmant w := by simp only [fmant]; omega
        exact_mod_cast this
      have vv : v.toRat = ((fmant w : Rat) - 1) * fulp w := by
        rw [fp_toRat v rfl, fp_mag v he, ← f1]
        show (fmant v : Rat) * fulp w = _
        generalize (fmant v : Rat) = a
        grind
      refine ⟨v, ?_, ?_⟩
      · rw [hv, vv]; exact Rat.mul_lt_mul_of_pos_right (by grind) u0
      · rw [hv, vv]
        simp only [flo, hF0, false_and, ite_false]
        generalize ((2 * fmant w - 1 : Nat) : Rat) = d at *
        generalize (fmant w : Rat) = m at *
        generalize fulp w = b at *
        grind
  obtain ⟨vl, vl1, vl2⟩ := lower
  have hl := fp_down X w.toRat vl.toRat (fmant w % 2 = 0) vl1 (h vl).1
    (fun eq ne => even ((h vl).2 eq ne))
  rw [← vl2] at hl
  by_cases mx : w.exponent.val = 2046 ∧ w.fraction.val = 2 ^ 52 - 1
  · have top : fhi w = 2 ^ 1024 - 2 ^ 970 := by
      simp only [fhi, fmant, fulp, mx.1, mx.2]
      decide +kernel
    exact ⟨hn, he, hl, .inl (by rw [top]; exact hX)⟩
  have upper : ∃ v : FiniteFloat, w.toRat < v.toRat ∧ fhi w = (w.toRat + v.toRat) / 2 := by
    have hv' : ∃ v : FiniteFloat, v.toRat = ((fmant w : Rat) + 1) * fulp w := by
      by_cases hF1 : w.fraction.val + 1 < 2 ^ 52
      · let v : FiniteFloat := ⟨false, w.exponent, ⟨w.fraction.val + 1, hF1⟩⟩
        refine ⟨v, ?_⟩
        rw [fp_toRat v rfl, fp_mag v he]
        have : fmant v = fmant w + 1 := by simp only [v, fmant]; omega
        rw [this, Rat.natCast_add]
        rfl
      · let v : FiniteFloat := ⟨false, ⟨w.exponent.val + 1, by omega⟩, ⟨0, by decide⟩⟩
        refine ⟨v, ?_⟩
        rw [fp_toRat v rfl, fp_mag v (by simp [v])]
        have f1 : fmant w + 1 = 2 * fmant v := by simp only [v, fmant]; omega
        have f2 : fulp v = fulp w * 2 := by
          simp only [v, fulp]
          rw [← Rat.zpow_add_one (by decide)]
          congr 1
          omega
        have f3 : ((fmant w : Nat) : Rat) + 1 = 2 * (fmant v : Rat) := by exact_mod_cast f1
        rw [f2, f3]
        generalize (fmant v : Rat) = a
        generalize fulp w = b
        grind
    obtain ⟨v, hv'⟩ := hv'
    refine ⟨v, by rw [hv', hv]; exact Rat.mul_lt_mul_of_pos_right (by grind) u0, ?_⟩
    rw [hv', hv]
    have : ((2 * fmant w + 1 : Nat) : Rat) = 2 * (fmant w : Rat) + 1 := by
      simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
    simp only [fhi, this]
    grind
  obtain ⟨vu, vu1, vu2⟩ := upper
  have hu := fp_up X w.toRat vu.toRat (fmant w % 2 = 0) vu1 (h vu).1
    (fun eq ne => even ((h vu).2 eq ne))
  rw [← vu2] at hu
  exact ⟨hn, he, hl, hu⟩

theorem mid_pos (X : Rat) (v : FiniteFloat) (h : Mid X v) : 0 < X := by
  have lo := rm_lo X v h
  have m := rm_fmant_ge v
  have u0 := rm_fulp_pos v
  generalize (fmant v : Rat) = M at *
  generalize fulp v = u at *
  have : 0 < (M - 1 / 2) * u := Rat.mul_pos (by grind) u0
  rcases lo with lo | ⟨lo, -⟩ <;> grind

/-- No two normal floats of different exponents both have `X` between their midpoints. -/
theorem rm_unique_lt (X : Rat) (a b : FiniteFloat) (ha : Mid X a) (hb : Mid X b)
    (lt : a.exponent.val < b.exponent.val) : False := by
  have lo := rm_lo2 X b hb (by have := ha.1; omega)
  have hi := rm_hi X a ha
  have ua := rm_fulp_pos a
  have ub : fulp a * 2 ≤ fulp b := by
    have e : fulp a * 2 = 2 ^ ((a.exponent.val : Int) - 1075 + 1) := (Rat.zpow_add_one (by decide) _).symm
    rw [e]
    exact rm_two_zpow_le _ _ (by omega)
  by_cases top : fmant a = 9007199254740991
  · have hm : (fmant a : Rat) = 9007199254740991 := by rw [top]; rfl
    rw [hm] at hi
    have odd : ¬ fmant a % 2 = 0 := by rw [top]; decide
    generalize fulp a = u at *
    generalize fulp b = u' at *
    rcases hi with hi | ⟨hi, ev⟩
    · grind
    · exact odd ev
  · have m2 : (fmant a : Rat) ≤ 9007199254740990 := by
      have : fmant a ≤ 9007199254740990 := by have := a.fraction.isLt; simp only [fmant] at top ⊢; omega
      exact_mod_cast this
    have := Rat.mul_le_mul_of_nonneg_right m2 (Rat.le_of_lt ua)
    generalize (fmant a : Rat) = M at *
    generalize fulp a = u at *
    generalize fulp b = u' at *
    rcases hi with hi | ⟨hi, -⟩ <;> grind

/-- No two normal floats of one exponent and different significands both have `X` between
their midpoints. -/
theorem rm_unique_same (X : Rat) (a b : FiniteFloat) (ha : Mid X a) (hb : Mid X b)
    (he : a.exponent = b.exponent) (lt : fmant a < fmant b) : False := by
  have u : fulp b = fulp a := by simp only [fulp, he]
  have hi := rm_hi X a ha
  have lo := rm_lo X b hb
  rw [u] at lo
  have ua := rm_fulp_pos a
  by_cases adj : fmant b = fmant a + 1
  · have c : (fmant b : Rat) = (fmant a : Rat) + 1 := by rw [adj]; exact_mod_cast rfl
    have par : fmant a % 2 = 0 → fmant b % 2 = 0 → False := by omega
    rw [c] at lo
    generalize (fmant a : Rat) = A at *
    generalize fulp a = w at *
    rcases hi with hi | ⟨hi, ea⟩ <;> rcases lo with lo | ⟨lo, eb⟩
    · grind
    · grind
    · grind
    · exact par ea eb
  · have c : (fmant a : Rat) + 2 ≤ (fmant b : Rat) := by
      exact_mod_cast (show fmant a + 2 ≤ fmant b by omega)
    have := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt ua)
    generalize (fmant a : Rat) = A at *
    generalize (fmant b : Rat) = B at *
    generalize fulp a = w at *
    rcases hi with hi | ⟨hi, -⟩ <;> rcases lo with lo | ⟨lo, -⟩ <;> grind

theorem mid_unique (X : Rat) (a b : FiniteFloat) (ha : Mid X a) (hb : Mid X b) :
    a.exponent = b.exponent ∧ a.fraction = b.fraction := by
  rcases Nat.lt_trichotomy a.exponent.val b.exponent.val with lt | eq | gt
  · exact (rm_unique_lt X a b ha hb lt).elim
  · have he : a.exponent = b.exponent := Fin.ext eq
    refine ⟨he, ?_⟩
    rcases Nat.lt_trichotomy (fmant a) (fmant b) with lt | eqm | gt
    · exact (rm_unique_same X a b ha hb he lt).elim
    · exact Fin.ext (by simp only [fmant] at eqm; omega)
    · exact (rm_unique_same X b a hb ha he.symm gt).elim
  · exact (rm_unique_lt X b a hb ha gt).elim

theorem mid_bounds (X : Rat) (v : FiniteFloat) (h : Mid X v)
    (notMax : ¬ (v.exponent.val = 2046 ∧ v.fraction.val = 2 ^ 52 - 1))
    (notMin : ¬ (v.exponent.val = 1 ∧ v.fraction.val = 0)) :
    (22250738585072014 : Rat) * 10 ^ (-324 : Int) ≤ X ∧ X ≤ (17976931348623158 : Rat) * 10 ^ (292 : Int) := by
  have he := h.1
  have u0 := rm_fulp_pos v
  constructor
  · by_cases e1 : v.exponent.val = 1
    · have m : (4503599627370497 : Rat) ≤ (fmant v : Rat) := by
        have : 4503599627370497 ≤ fmant v := by simp only [fmant]; omega
        exact_mod_cast this
      have u : fulp v = 2 ^ (-1074 : Int) := by simp only [fulp, e1]; rfl
      have := Rat.mul_le_mul_of_nonneg_right m (Rat.le_of_lt u0)
      have lo := rm_lo X v h
      rw [u] at lo this
      have k : (22250738585072014 : Rat) * 10 ^ (-324 : Int) ≤
          (4503599627370497 - 1 / 2) * 2 ^ (-1074 : Int) := by decide +kernel
      generalize (fmant v : Rat) = M at *
      generalize (2 : Rat) ^ (-1074 : Int) = u at *
      generalize (22250738585072014 : Rat) * 10 ^ (-324 : Int) = L at *
      rcases lo with lo | ⟨lo, -⟩ <;> grind
    · have lo := rm_lo2 X v h (by omega)
      have mono : (2 : Rat) ^ (-1073 : Int) ≤ fulp v := rm_two_zpow_le _ _ (by omega)
      have := Rat.mul_le_mul_of_nonneg_left mono (show (0 : Rat) ≤ 4503599627370496 - 1 / 4 by decide +kernel)
      have k : (22250738585072014 : Rat) * 10 ^ (-324 : Int) ≤
          (4503599627370496 - 1 / 4) * 2 ^ (-1073 : Int) := by decide +kernel
      generalize fulp v = u at *
      generalize (2 : Rat) ^ (-1073 : Int) = u' at *
      generalize (22250738585072014 : Rat) * 10 ^ (-324 : Int) = L at *
      grind
  · have hi := rm_hi X v h
    have k : (9007199254740991 + 1 / 2 : Rat) * 2 ^ (970 : Int) ≤ (17976931348623158 : Rat) * 10 ^ (292 : Int) ∧
        (9007199254740990 + 1 / 2 : Rat) * 2 ^ (971 : Int) ≤ (17976931348623158 : Rat) * 10 ^ (292 : Int) := by
      decide +kernel
    have bound : ((fmant v : Rat) + 1 / 2) * fulp v ≤ (17976931348623158 : Rat) * 10 ^ (292 : Int) := by
      by_cases e2046 : v.exponent.val = 2046
      · have m : (fmant v : Rat) + 1 / 2 ≤ 9007199254740990 + 1 / 2 := by
          have : fmant v ≤ 9007199254740990 := by
            have := v.fraction.isLt; simp only [fmant]; omega
          have : (fmant v : Rat) ≤ 9007199254740990 := by exact_mod_cast this
          grind
        have u : fulp v = 2 ^ (971 : Int) := by simp only [fulp, e2046]; rfl
        rw [u]
        exact Std.le_trans (Rat.mul_le_mul_of_nonneg_right m (Rat.zpow_nonneg (by decide))) k.2
      · have m : (fmant v : Rat) + 1 / 2 ≤ 9007199254740991 + 1 / 2 := by
          have := rm_fmant_le v
          grind
        have mono : fulp v ≤ (2 : Rat) ^ (970 : Int) := rm_two_zpow_le _ _ (by have := v.exponent.isLt; omega)
        have s1 := Rat.mul_le_mul_of_nonneg_right m (Rat.le_of_lt u0)
        have s2 := Rat.mul_le_mul_of_nonneg_left mono (show (0 : Rat) ≤ 9007199254740991 + 1 / 2 by decide +kernel)
        exact Std.le_trans s1 (Std.le_trans s2 k.1)
    rcases hi with hi | ⟨hi, -⟩
    · exact Rat.le_of_lt (Std.lt_of_lt_of_le hi bound)
    · rw [hi]; exact bound

end DecimalLaws
