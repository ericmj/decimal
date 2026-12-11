module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.FloatBase

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)

namespace DecimalLaws

/-- The side of a midpoint on which `X` lies when `a` is at least as near to it as `b`
above `a`. -/
theorem fp_up (X a b : Rat) (P : Prop) (hab : a < b)
    (h1 : (a - X) * (a - X) ≤ (b - X) * (b - X))
    (h2 : (a - X) * (a - X) = (b - X) * (b - X) → b ≠ a → P) :
    X < (a + b) / 2 ∨ (X = (a + b) / 2 ∧ P) := by
  have key : (b - X) * (b - X) - (a - X) * (a - X) = (b - a) * (a + b - 2 * X) := by grind
  by_cases lt : X < (a + b) / 2
  · exact .inl lt
  by_cases eq : X = (a + b) / 2
  · exact .inr ⟨eq, h2 (by subst eq; grind) (Rat.ne_of_gt hab)⟩
  exfalso
  have neg : a + b - 2 * X < 0 := by grind
  have : (b - a) * (a + b - 2 * X) < 0 := (Rat.mul_neg_iff_of_pos_left (by grind)).mpr neg
  grind

/-- The side of a midpoint on which `X` lies when `a` is at least as near to it as `b`
below `a`. -/
theorem fp_down (X a b : Rat) (P : Prop) (hab : b < a)
    (h1 : (a - X) * (a - X) ≤ (b - X) * (b - X))
    (h2 : (a - X) * (a - X) = (b - X) * (b - X) → b ≠ a → P) :
    (a + b) / 2 < X ∨ ((a + b) / 2 = X ∧ P) := by
  have key : (b - X) * (b - X) - (a - X) * (a - X) = (a - b) * (2 * X - a - b) := by grind
  by_cases lt : (a + b) / 2 < X
  · exact .inl lt
  by_cases eq : (a + b) / 2 = X
  · exact .inr ⟨eq, h2 (by subst eq; grind) (Rat.ne_of_lt hab)⟩
  exfalso
  have neg : 2 * X - a - b < 0 := by grind
  have : (a - b) * (2 * X - a - b) < 0 := (Rat.mul_neg_iff_of_pos_left (by grind)).mpr neg
  grind

/-- A value `a` at or below `X` is strictly nearer to it than any value below `a`. -/
theorem fp_closer (X a t : Rat) (ht : t < a) (ha : a ≤ X) :
    (a - X) * (a - X) < (t - X) * (t - X) := by
  have p : 0 ≤ X - a := by grind
  have q : X - a < X - t := by grind
  have r1 : (X - a) * (X - a) ≤ (X - a) * (X - t) := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt q) p
  have r2 : (X - a) * (X - t) < (X - t) * (X - t) := Rat.mul_lt_mul_of_pos_right q (by grind)
  grind

theorem fp_mag_nonneg (v : FiniteFloat) : 0 ≤ v.magnitude := by
  unfold FiniteFloat.magnitude
  split
  · split
    · exact Rat.le_refl
    · exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.zpow_nonneg (by decide))
  · exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.zpow_nonneg (by decide))

theorem fp_toRat (v : FiniteFloat) (h : v.negative = false) : v.toRat = v.magnitude := by
  simp [FiniteFloat.toRat, h]

theorem fp_mag (v : FiniteFloat) (h : v.exponent.val ≠ 0) :
    v.magnitude = (fmant v : Rat) * fulp v := by
  simp [FiniteFloat.magnitude, h, fmant, fulp]

theorem fp_mag_sub (v : FiniteFloat) (h : v.exponent.val = 0) :
    v.magnitude = (v.fraction.val : Rat) * 2 ^ (-1074 : Int) := by
  unfold FiniteFloat.magnitude
  rw [ite_eq_left h]
  split
  · rename_i f
    rw [f, Rat.natCast_ofNat (a := 0), Rat.zero_mul]
  · rfl

theorem fp_min_normal : (⟨false, 1, 0⟩ : FiniteFloat).toRat = 2 ^ 52 * 2 ^ (-1074 : Int) := by
  decide +kernel

theorem fp_max_normal : (2 : Rat) ^ 52 * 2 ^ (971 : Int) = 2 ^ 52 * 2 ^ ((2046 : Nat) - 1075 : Int) := by
  decide +kernel

/-- A positive value from the smallest normal magnitude up to the largest binade rounds
to a positive normal float between the midpoints to its neighbours. -/
theorem fp_mid (X : Rat) (v : FiniteFloat) (lo : (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) ≤ X)
    (hi : 2 * X < (2 : Rat) ^ 52 * 2 ^ (971 : Int)) (h : FiniteFloat.Nearest X v) :
    v.negative = false ∧ Mid X v := by
  have t0 : (0 : Rat) < 2 ^ (-1074 : Int) := Rat.zpow_pos (by decide)
  have good : v.negative = false ∧ v.exponent.val ≠ 0 := by
    apply Classical.byContradiction
    intro bad
    have small : v.toRat < 2 ^ 52 * 2 ^ (-1074 : Int) := by
      cases hn : v.negative
      · have he : v.exponent.val = 0 := Classical.byContradiction fun ne => bad ⟨hn, ne⟩
        have hF := v.fraction.isLt
        rw [fp_toRat v hn, fp_mag_sub v he]
        exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hF) t0
      · have m0 := fp_mag_nonneg v
        have : (0 : Rat) < 2 ^ 52 * 2 ^ (-1074 : Int) := Rat.mul_pos (by decide) t0
        simp only [FiniteFloat.toRat, hn, ite_true]
        grind
    have near := (h ⟨false, 1, 0⟩).1
    rw [fp_min_normal] at near
    exact absurd near (Rat.not_le.mpr (fp_closer X _ _ small lo))
  obtain ⟨hn, he⟩ := good
  have hv : v.toRat = (fmant v : Rat) * fulp v := by rw [fp_toRat v hn, fp_mag v he]
  have u0 : (0 : Rat) < fulp v := Rat.zpow_pos (by decide)
  have hF := v.fraction.isLt
  have hE := v.exponent.isLt
  have M52 : (2 : Rat) ^ 52 ≤ (fmant v : Rat) := by
    have : 2 ^ 52 ≤ fmant v := by simp [fmant]
    exact_mod_cast this
  have v0 : 0 < v.toRat := by
    rw [hv]; exact Rat.mul_pos (Std.lt_of_lt_of_le (by decide) M52) u0
  have even : (v.fraction.val % 2 = 0) → fmant v % 2 = 0 := by
    intro h; simp only [fmant]; omega
  -- `v` is at most `2 * X`, so below the largest binade.
  have top : v.exponent.val < 2046 := by
    apply Classical.byContradiction
    intro big
    have e2046 : v.exponent.val = 2046 := by omega
    have z := (h ⟨false, 0, 0⟩).1
    rw [FiniteFloat.toRat_zero] at z
    have le2 : v.toRat ≤ 2 * X := by
      apply Classical.byContradiction
      intro gt
      have : 0 < v.toRat * (v.toRat - 2 * X) := Rat.mul_pos v0 (by grind)
      grind
    have big : (2 : Rat) ^ 52 * 2 ^ (971 : Int) ≤ v.toRat := by
      rw [hv, fp_max_normal]
      have : fulp v = 2 ^ ((2046 : Nat) - 1075 : Int) := by simp only [fulp, e2046]
      rw [this]
      exact Rat.mul_le_mul_of_nonneg_right M52 (Rat.zpow_nonneg (by decide))
    grind
  have upper : ∃ w : FiniteFloat, v.toRat < w.toRat ∧ fhi v = (v.toRat + w.toRat) / 2 := by
    have hw : ∃ w : FiniteFloat, w.toRat = ((fmant v : Rat) + 1) * fulp v := by
      by_cases hF1 : v.fraction.val + 1 < 2 ^ 52
      · let w : FiniteFloat := ⟨false, v.exponent, ⟨v.fraction.val + 1, hF1⟩⟩
        refine ⟨w, ?_⟩
        rw [fp_toRat w rfl, fp_mag w he]
        have : fmant w = fmant v + 1 := by simp only [w, fmant]; omega
        rw [this, Rat.natCast_add]
        rfl
      · let w : FiniteFloat := ⟨false, ⟨v.exponent.val + 1, by omega⟩, ⟨0, by decide⟩⟩
        refine ⟨w, ?_⟩
        rw [fp_toRat w rfl, fp_mag w (by simp [w])]
        have f1 : fmant v + 1 = 2 * fmant w := by simp only [w, fmant]; omega
        have f2 : fulp w = fulp v * 2 := by
          simp only [w, fulp]
          rw [← Rat.zpow_add_one (by decide)]
          congr 1
          omega
        have f3 : ((fmant v : Nat) : Rat) + 1 = 2 * (fmant w : Rat) := by exact_mod_cast f1
        rw [f2, f3]
        generalize (fmant w : Rat) = a
        generalize fulp v = b
        grind
    obtain ⟨w, hw⟩ := hw
    refine ⟨w, by rw [hw, hv]; exact Rat.mul_lt_mul_of_pos_right (by grind) u0, ?_⟩
    rw [hw, hv]
    have : ((2 * fmant v + 1 : Nat) : Rat) = 2 * (fmant v : Rat) + 1 := by
      simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
    simp only [fhi, this]
    grind
  have lower : ∃ w : FiniteFloat, w.toRat < v.toRat ∧ flo v = (v.toRat + w.toRat) / 2 := by
    by_cases hF0 : v.fraction.val = 0
    · by_cases hE1 : 1 < v.exponent.val
      · let w : FiniteFloat := ⟨false, ⟨v.exponent.val - 1, by omega⟩, ⟨2 ^ 52 - 1, by decide⟩⟩
        have f1 : 2 * fmant w + 1 = 4 * fmant v - 1 := by simp only [w, fmant]; omega
        have f2 : fulp v = fulp w * 2 := by
          simp only [w, fulp]
          rw [← Rat.zpow_add_one (by decide)]
          congr 1
          omega
        have f3 : ((4 * fmant v - 1 : Nat) : Rat) = 2 * (fmant w : Rat) + 1 := by
          rw [← f1]; simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
        have f4 : (fmant v : Rat) * 2 = (fmant w : Rat) + 1 := by
          have : fmant v * 2 = fmant w + 1 := by simp only [w, fmant, hF0]
          exact_mod_cast this
        have b0 : 0 < fulp w := Rat.zpow_pos (by decide)
        refine ⟨w, ?_, ?_⟩
        · rw [hv, fp_toRat w rfl, fp_mag w (by simp only [w]; omega), f2]
          generalize (fmant w : Rat) = a at *
          generalize (fmant v : Rat) = m at *
          generalize fulp w = b at *
          have : b * a < b * (a + 1) := Rat.mul_lt_mul_of_pos_left (by grind) b0
          have e : m * (b * 2) = (m * 2) * b := by grind
          rw [e, f4]
          grind
        · rw [hv, fp_toRat w rfl, fp_mag w (by simp only [w]; omega)]
          simp only [flo, hF0, hE1, and_self, ite_true, f3, f2]
          generalize (fmant w : Rat) = a at *
          generalize (fmant v : Rat) = m at *
          generalize fulp w = b at *
          have e : m * (b * 2) = (m * 2) * b := by grind
          rw [e, f4]
          grind
      · have e1 : v.exponent.val = 1 := by omega
        let w : FiniteFloat := ⟨false, ⟨0, by decide⟩, ⟨2 ^ 52 - 1, by decide⟩⟩
        have f1 : fulp v = 2 ^ (-1074 : Int) := by simp only [fulp, e1]; rfl
        have f2 : ((2 ^ 52 - 1 : Nat) : Rat) + 1 = fmant v := by
          have : 2 ^ 52 - 1 + 1 = fmant v := by simp only [fmant, hF0]
          exact_mod_cast this
        have f3 : ((2 * fmant v - 1 : Nat) : Rat) + 1 = 2 * (fmant v : Rat) := by
          have : 2 * fmant v - 1 + 1 = 2 * fmant v := by simp only [fmant]; omega
          exact_mod_cast this
        have wv : w.toRat = ((fmant v : Rat) - 1) * fulp v := by
          rw [fp_toRat w rfl, fp_mag_sub w rfl, f1]
          show ((2 ^ 52 - 1 : Nat) : Rat) * _ = _
          rw [← f2]
          grind
        refine ⟨w, ?_, ?_⟩
        · rw [hv, wv]; exact Rat.mul_lt_mul_of_pos_right (by grind) u0
        · rw [hv, wv]
          simp only [flo, hF0, show ¬ 1 < v.exponent.val by omega, and_false, ite_false]
          generalize ((2 * fmant v - 1 : Nat) : Rat) = d at *
          generalize (fmant v : Rat) = m at *
          generalize fulp v = b at *
          grind
    · let w : FiniteFloat := ⟨false, v.exponent, ⟨v.fraction.val - 1, by omega⟩⟩
      have f1 : (fmant w : Rat) + 1 = fmant v := by
        have : fmant w + 1 = fmant v := by simp only [w, fmant]; omega
        exact_mod_cast this
      have f3 : ((2 * fmant v - 1 : Nat) : Rat) + 1 = 2 * (fmant v : Rat) := by
        have : 2 * fmant v - 1 + 1 = 2 * fmant v := by simp only [fmant]; omega
        exact_mod_cast this
      have wv : w.toRat = ((fmant v : Rat) - 1) * fulp v := by
        rw [fp_toRat w rfl, fp_mag w he, ← f1]
        show (fmant w : Rat) * fulp v = _
        generalize (fmant w : Rat) = a
        grind
      refine ⟨w, ?_, ?_⟩
      · rw [hv, wv]; exact Rat.mul_lt_mul_of_pos_right (by grind) u0
      · rw [hv, wv]
        simp only [flo, hF0, false_and, ite_false]
        generalize ((2 * fmant v - 1 : Nat) : Rat) = d at *
        generalize (fmant v : Rat) = m at *
        generalize fulp v = b at *
        grind
  obtain ⟨wu, wu1, wu2⟩ := upper
  obtain ⟨wl, wl1, wl2⟩ := lower
  have hu := fp_up X v.toRat wu.toRat (fmant v % 2 = 0) wu1 (h wu).1
    (fun eq ne => even ((h wu).2 eq ne))
  have hl := fp_down X v.toRat wl.toRat (fmant v % 2 = 0) wl1 (h wl).1
    (fun eq ne => even ((h wl).2 eq ne))
  rw [← wu2] at hu
  rw [← wl2] at hl
  exact ⟨hn, he, hl, hu⟩

theorem fp_pow10 (k : Nat) (hk : k ≤ 22) :
    ∃ P : FiniteFloat, Elixir.Decimal.«float_pow10/1» (.integer k) = .ok (.float P) ∧
      P.negative = false ∧ P.toRat = ((10 ^ k : Nat) : Rat) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨
      k = 21 ∨ k = 22 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, rfl, by decide +kernel⟩

theorem fp_some {o : Option FiniteFloat} (h : o.isSome) : ∃ v, o = some v := by
  cases o with
  | none => simp at h
  | some v => exact ⟨v, rfl⟩

theorem fp_nonneg_of_pos (v : FiniteFloat) (h : 0 < v.toRat) : v.negative = false := by
  cases hv : v.negative
  · rfl
  · have m0 := fp_mag_nonneg v
    simp only [FiniteFloat.toRat, hv, ite_true] at h
    grind

/-- A coefficient up to `2 ^ 53` converts to the float of its value. -/
theorem fp_ofInt (c : Nat) (c1 : 1 ≤ c) (c53 : c ≤ 2 ^ 53) :
    ∃ cf : FiniteFloat, FiniteFloat.ofInt c = some cf ∧ cf.negative = false ∧ cf.toRat = (c : Rat) := by
  obtain ⟨cf, hcf, hcv⟩ := FiniteFloat.ofInt_exact c (by simp only [Int.natAbs_natCast]; exact c53)
  have hc : ((c : Int) : Rat) = (c : Rat) := Rat.intCast_natCast c
  rw [hc] at hcv
  have c0 : (0 : Rat) < c := Rat.natCast_pos.mpr (by omega)
  exact ⟨cf, hcf, fp_nonneg_of_pos cf (by rw [hcv]; exact c0), hcv⟩

theorem fp_mul_code (c : Nat) (c1 : 1 ≤ c) (c53 : c ≤ 2 ^ 53) (P : FiniteFloat)
    (Pn : P.negative = false) (k : Nat) (hk : k ≤ 22) (hP : P.toRat = ((10 ^ k : Nat) : Rat)) :
    ∃ v, Erlang.erlang.«*/2» (.integer c) (.float P) = .ok (.float v) ∧
      FiniteFloat.Nearest ((c : Rat) * ((10 ^ k : Nat) : Rat)) v := by
  obtain ⟨cf, hcf, cn, hcv⟩ := fp_ofInt c c1 c53
  have le : c * 10 ^ k ≤ 2 ^ 53 * 10 ^ 22 :=
    Nat.mul_le_mul c53 (Nat.pow_le_pow_right (by decide) hk)
  have small : cf.magnitude * P.magnitude < 2 ^ 1024 - 2 ^ 970 := by
    rw [← fp_toRat cf cn, ← fp_toRat P Pn, hcv, hP, ← Rat.natCast_mul]
    have b : ((2 ^ 53 * 10 ^ 22 : Nat) : Rat) < 2 ^ 1024 - 2 ^ 970 := by decide +kernel
    exact Std.lt_of_le_of_lt (Rat.natCast_le_natCast.mpr le) b
  obtain ⟨v, hv⟩ := fp_some (FiniteFloat.mul_isSome_of_lt cf P small)
  refine ⟨v, ?_, ?_⟩
  · have e : Erlang.erlang.«*/2» (.integer c) (.float P) =
        (FiniteFloat.ofInt c >>= (·.mul P)).elim (throw (.error (.atom "badarith")))
          fun value => .ok (.float value) := rfl
    rw [e, hcf, Option.bind_eq_bind, Option.bind_some, hv]
    rfl
  · have := FiniteFloat.mul_nearest hv
    rwa [hcv, hP] at this

theorem fp_div_code (c : Nat) (c1 : 1 ≤ c) (c53 : c ≤ 2 ^ 53) (P : FiniteFloat)
    (Pn : P.negative = false) (k : Nat) (hP : P.toRat = ((10 ^ k : Nat) : Rat)) :
    ∃ v, Erlang.erlang.«//2» (.integer c) (.float P) = .ok (.float v) ∧
      FiniteFloat.Nearest ((c : Rat) / ((10 ^ k : Nat) : Rat)) v := by
  obtain ⟨cf, hcf, cn, hcv⟩ := fp_ofInt c c1 c53
  have D1 : (1 : Rat) ≤ ((10 ^ k : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))))
  have nz : P.toRat ≠ 0 := by rw [hP]; intro z; rw [z] at D1; exact absurd D1 (by decide)
  have small : cf.magnitude < (2 ^ 1024 - 2 ^ 970) * P.magnitude := by
    rw [← fp_toRat cf cn, ← fp_toRat P Pn, hcv, hP]
    have b : ((2 ^ 53 : Nat) : Rat) < 2 ^ 1024 - 2 ^ 970 := by decide +kernel
    have c' : (c : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := Rat.natCast_le_natCast.mpr c53
    have pos : (0 : Rat) ≤ 2 ^ 1024 - 2 ^ 970 := by decide +kernel
    have : ((2 : Rat) ^ 1024 - 2 ^ 970) * 1 ≤ (2 ^ 1024 - 2 ^ 970) * ((10 ^ k : Nat) : Rat) :=
      Rat.mul_le_mul_of_nonneg_left D1 pos
    generalize (2 : Rat) ^ 1024 - 2 ^ 970 = B at *
    generalize ((2 ^ 53 : Nat) : Rat) = A at *
    grind
  obtain ⟨v, hv⟩ := fp_some (FiniteFloat.div_isSome_of_lt cf P nz small)
  refine ⟨v, ?_, ?_⟩
  · have e : Erlang.erlang.«//2» (.integer c) (.float P) =
        (FiniteFloat.ofInt c >>= (·.div P)).elim (throw (.error (.atom "badarith")))
          fun value => .ok (.float value) := rfl
    rw [e, hcf, Option.bind_eq_bind, Option.bind_some, hv]
    rfl
  · have := FiniteFloat.div_nearest hv
    rwa [hcv, hP] at this

theorem fp_bounds_mul (c : Nat) (c1 : 1 ≤ c) (c53 : c ≤ 2 ^ 53) (k : Nat) (hk : k ≤ 22) :
    (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) ≤ (c : Rat) * ((10 ^ k : Nat) : Rat) ∧
      2 * ((c : Rat) * ((10 ^ k : Nat) : Rat)) < (2 : Rat) ^ 52 * 2 ^ (971 : Int) := by
  rw [← Rat.natCast_mul]
  have le : c * 10 ^ k ≤ 2 ^ 53 * 10 ^ 22 :=
    Nat.mul_le_mul c53 (Nat.pow_le_pow_right (by decide) hk)
  have ge : 1 ≤ c * 10 ^ k := Nat.mul_le_mul c1 (Nat.pow_pos (by decide))
  have le' := Rat.natCast_le_natCast.mpr le
  have ge' : ((1 : Nat) : Rat) ≤ _ := Rat.natCast_le_natCast.mpr ge
  have a : (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) ≤ ((1 : Nat) : Rat) := by decide +kernel
  have b : 2 * ((2 ^ 53 * 10 ^ 22 : Nat) : Rat) < (2 : Rat) ^ 52 * 2 ^ (971 : Int) := by decide +kernel
  generalize ((c * 10 ^ k : Nat) : Rat) = X at *
  generalize ((2 ^ 53 * 10 ^ 22 : Nat) : Rat) = B at *
  generalize (2 : Rat) ^ 52 * 2 ^ (971 : Int) = H at *
  generalize (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) = L at *
  generalize ((1 : Nat) : Rat) = O at *
  constructor <;> grind

theorem fp_bounds_div (c : Nat) (c1 : 1 ≤ c) (c53 : c ≤ 2 ^ 53) (k : Nat) (hk : k ≤ 22) :
    (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) ≤ (c : Rat) / ((10 ^ k : Nat) : Rat) ∧
      2 * ((c : Rat) / ((10 ^ k : Nat) : Rat)) < (2 : Rat) ^ 52 * 2 ^ (971 : Int) := by
  have D1 : (1 : Rat) ≤ ((10 ^ k : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))))
  have D22 : ((10 ^ k : Nat) : Rat) ≤ ((10 ^ 22 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) hk)
  have C1 : (1 : Rat) ≤ (c : Rat) := Rat.natCast_le_natCast.mpr c1
  have C53 : (c : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := Rat.natCast_le_natCast.mpr c53
  have a : (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) * ((10 ^ 22 : Nat) : Rat) ≤ 1 := by decide +kernel
  have b : 2 * ((2 ^ 53 : Nat) : Rat) < (2 : Rat) ^ 52 * 2 ^ (971 : Int) := by decide +kernel
  have L0 : (0 : Rat) ≤ (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) :=
    Rat.mul_nonneg (by decide) (Rat.zpow_nonneg (by decide))
  have cancel : (c : Rat) / ((10 ^ k : Nat) : Rat) * ((10 ^ k : Nat) : Rat) = c := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by intro z; rw [z] at D1; exact absurd D1 (by decide)),
      Rat.mul_one]
  generalize (c : Rat) / ((10 ^ k : Nat) : Rat) = X at *
  generalize ((10 ^ k : Nat) : Rat) = D at *
  generalize ((10 ^ 22 : Nat) : Rat) = T at *
  generalize ((2 ^ 53 : Nat) : Rat) = B at *
  generalize (2 : Rat) ^ 52 * 2 ^ (971 : Int) = H at *
  generalize (2 : Rat) ^ 52 * 2 ^ (-1074 : Int) = L at *
  generalize (c : Rat) = C at *
  have X0 : 0 ≤ X := by
    apply Classical.byContradiction
    intro n
    have : X * D < 0 := (Rat.mul_neg_iff_of_pos_right (by grind)).mpr (by grind)
    grind
  have h1 : X * 1 ≤ X * D := Rat.mul_le_mul_of_nonneg_left D1 X0
  have h2 : L * D ≤ L * T := Rat.mul_le_mul_of_nonneg_left D22 L0
  constructor
  · apply Classical.byContradiction
    intro n
    have : X * D < L * D := Rat.mul_lt_mul_of_pos_right (by grind) (by grind)
    grind
  · grind

theorem fast_code (D : Dispatcher) (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int)
    (c1 : 1 ≤ c) (c53 : c ≤ 2 ^ 53) (elo : -22 ≤ e) (ehi : e ≤ 22) :
    ∃ v : FiniteFloat, Elixir.Decimal.«to_float/1» D (dec s c e) = .ok (.float v) ∧
      v.negative = decide (s = -1) ∧ Mid (dval c e) v := by
  rw [Elixir.Decimal.«to_float/1».eq_def]
  dl_maps
  split
  · rename_i h _; simp at h; omega
  · rename_i h _; simp at h; omega
  simp only [Erlang.erlang.«is_integer/1».eq_1, gt_int, le_int, ge_int, eq_int,
    tb_of_pos (show (0 : Int) < c by omega), tb_of_pos (show (c : Int) ≤ 9007199254740992 by omega),
    tb_of_pos elo, tb_of_pos ehi, Term.true, Result.ofExcept_ok, rand_true, rguard_true, rok_bind]
  by_cases e0 : 0 ≤ e
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    have hk : k ≤ 22 := by omega
    obtain ⟨P, hP, Pn, Pv⟩ := fp_pow10 k hk
    obtain ⟨v, hv, near⟩ := fp_mul_code c c1 c53 P Pn k hk Pv
    have dv : dval c k = (c : Rat) * ((10 ^ k : Nat) : Rat) := by
      simp only [dval, Rat.zpow_natCast, Rat.natCast_pow]; rfl
    rw [← dv] at near
    have bounds := fp_bounds_mul c c1 c53 k hk
    rw [← dv] at bounds
    simp only [tb_of_pos e0, rok_bind, hP, hv, Result.ofExcept_ok]
    obtain ⟨vn, mid⟩ := fp_mid _ v bounds.1 bounds.2 near
    rcases hs with rfl | rfl
    · refine ⟨v, ?_, by rw [vn]; rfl, mid⟩
      simp only [tb_of_neg (show ¬(1 : Int) = -1 by decide)]
      rfl
    · refine ⟨{ v with negative := !v.negative }, ?_, by simp [vn], mid⟩
      rfl
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
    have hk : k ≤ 22 := by omega
    obtain ⟨P, hP, Pn, Pv⟩ := fp_pow10 k hk
    obtain ⟨v, hv, near⟩ := fp_div_code c c1 c53 P Pn k Pv
    have dv : dval c (-(k : Int)) = (c : Rat) / ((10 ^ k : Nat) : Rat) := by
      simp only [dval, Rat.zpow_neg, Rat.zpow_natCast, Rat.natCast_pow, Rat.div_def]; rfl
    rw [← dv] at near
    have bounds := fp_bounds_div c c1 c53 k hk
    rw [← dv] at bounds
    simp only [tb_of_neg e0, rok_bind, neg_int, Int.neg_neg, hP, hv, Result.ofExcept_ok]
    obtain ⟨vn, mid⟩ := fp_mid _ v bounds.1 bounds.2 near
    rcases hs with rfl | rfl
    · refine ⟨v, ?_, by rw [vn]; rfl, mid⟩
      simp only [tb_of_neg (show ¬(1 : Int) = -1 by decide)]
      rfl
    · refine ⟨{ v with negative := !v.negative }, ?_, by simp [vn], mid⟩
      rfl

end DecimalLaws
