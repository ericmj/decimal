module

public import Lynx
public import DecimalLaws.PrecAddCode
public import DecimalLaws.AnyCtx4

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`add/2` rounds the exact sum of two finite decimals to `P` digits as
`rounded_to/3` does, under every rounding mode. Every path of `addMP` but the
bounded one passes the context the exact sum, or the exact sum with zeros
appended below more than `P` digits. The bounded path drops the low operand's
digits below the working exponent and keeps a sticky digit: the exact sum is
the operand it passes the context, of more than `P` digits, followed by some
digits `t`, and the sticky bit says whether `t` is nonzero, which is all a
directed rounding reads of them (`rndC_tail`).
-/

namespace DecimalLaws

/-- The exact sum of two finite decimals at the smaller exponent, as `exact_sum/2`
computes it. -/
def exactXP (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) : Int :=
  s1 * c1 * 10 ^ (e1 - min e1 e2).toNat + s2 * c2 * 10 ^ (e2 - min e1 e2).toNat

/-- The operand and sticky bit `r` that `add/2` passes to the context round to
`rounded_to/3` of the exact sum `X` at exponent `e`. -/
def RoundsToP (P : Nat) (m : Mode) (r : Int × Nat × Int × Bool) (X e : Int) : Prop :=
  r.2.1 ≠ 0 ∧ (r.2.2.2 = true → P < ndig r.2.1) ∧
    rndCtx P m r.1 r.2.1 r.2.2.1 r.2.2.2 = rndL P m (sgn X) X.natAbs e

theorem roundsTo_exactP (P : Nat) (m : Mode) (hP : 1 ≤ P) (r : Int × Nat × Int × Bool) (X e : Int) (hX : X ≠ 0)
    (h1 : r.1 = sgn X) (h2 : r.2.1 = X.natAbs) (h3 : r.2.2.1 = e) (h4 : r.2.2.2 = false) :
    RoundsToP P m r X e := by
  refine ⟨by omega, by simp [h4], ?_⟩
  rw [h4, h1, h2, h3]
  unfold rndCtx
  by_cases h : P < ndig X.natAbs
  · rw [ite_t h, rndC_eq P m _ _ _ hP h]
  · rw [ite_f h]; unfold rndL; rw [ite_f h]

theorem roundsTo_tailP (P : Nat) (m : Mode) (hP : 1 ≤ P) (r : Int × Nat × Int × Bool) (X e : Int)
    (h1 : r.1 = sgn X) (k t : Nat) (ht : t < 10 ^ k) (hA : X.natAbs = r.2.1 * 10 ^ k + t) (he : e = r.2.2.1 - k)
    (hs : r.2.2.2 = decide (t ≠ 0)) (hn : P < ndig r.2.1) : RoundsToP P m r X e := by
  have r1 := one_le_of_ndig hP hn
  refine ⟨by omega, fun _ => hn, ?_⟩
  unfold rndCtx
  rw [ite_t hn, hs, rndC_tail P m _ _ _ k t hP hn ht, h1, hA, he]

/-- The sticky digit: the operand `add_bounded/3` builds from the high part `H`
and the low part `Lq * M + Lr`, followed by some digits `t`, is the exact sum,
and its sticky bit says whether `t` is nonzero. -/
theorem sticky_arithP (m : Mode) (hs ls : Int) (hhs : hs = 1 ∨ hs = -1) (hls : ls = 1 ∨ ls = -1)
    (B H Lq Lr M : Nat) (hB : 1 ≤ B) (hM : 0 < M) (hLr : Lr < M) (big : B + Lq + 1 ≤ H) (s1 s2 : Int) :
    let st := stickyP (hs * H + ls * Lq) ls (decide (Lr ≠ 0))
    let Y : Int := hs * ((H * M : Nat) : Int) + ls * ((Lq * M : Nat) + Lr : Int)
    Y ≠ 0 ∧ addSignP m s1 s2 st.1 = sgn Y ∧ B ≤ st.1.natAbs ∧
      ∃ t : Nat, t < M ∧ Y.natAbs = st.1.natAbs * M + t ∧ st.2 = decide (t ≠ 0) := by
  intro st Y
  have e1 : (H - Lq) * M = H * M - Lq * M := Nat.sub_mul _ _ _
  have e2 : (H - Lq - 1) * M = H * M - Lq * M - M := by rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
  have e3 : (H + Lq) * M = H * M + Lq * M := Nat.add_mul _ _ _
  have hQ : Lq * M + 2 * M ≤ H * M := by
    have := Nat.mul_le_mul_right M (show Lq + 2 ≤ H by omega)
    rw [Nat.add_mul] at this; omega
  have ipos (x : Int) (h : 0 < x) : intSignP x = 1 := by unfold intSignP; simp [h]
  have ineg (x : Int) (h : x < 0) : intSignP x = -1 := by
    unfold intSignP; simp [h]; omega
  rcases hhs with rfl | rfl <;> rcases hls with rfl | rfl <;> by_cases z : Lr = 0
  · have hs : st = ((H : Int) + Lq, false) := by
      simp (disch := omega) only [st, stickyP, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignP_nonzero _ _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by simp; omega, 0, hM, ?_, by simp⟩
    have : ((H : Int) + Lq).natAbs = H + Lq := by omega
    simp only [this, e3, Y]; omega
  · have hs : st = ((H : Int) + Lq, true) := by
      simp (disch := omega) only [st, stickyP, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignP_nonzero _ _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by simp; omega, Lr, hLr, ?_, by simp [z]⟩
    have : ((H : Int) + Lq).natAbs = H + Lq := by omega
    simp only [this, e3, Y]; omega
  · have hs : st = ((H : Int) - Lq, false) := by
      simp (disch := omega) only [st, stickyP, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignP_nonzero _ _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, 0, hM, ?_, by simp⟩
    have : ((H : Int) - Lq).natAbs = H - Lq := by omega
    simp only [this, e1, Y]; omega
  · have hs : st = ((H : Int) - Lq - 1, true) := by
      simp (disch := omega) only [st, stickyP, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignP_nonzero _ _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, M - Lr, by omega, ?_, by simp; omega⟩
    have : ((H : Int) - Lq - 1).natAbs = H - Lq - 1 := by omega
    simp only [this, e2, Y]; omega
  · have hs : st = (-(H : Int) + Lq, false) := by
      simp (disch := omega) only [st, stickyP, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignP_nonzero _ _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, 0, hM, ?_, by simp⟩
    have : (-(H : Int) + Lq).natAbs = H - Lq := by omega
    simp only [this, e1, Y]; omega
  · have hs : st = (-(H : Int) + Lq + 1, true) := by
      simp (disch := omega) only [st, stickyP, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignP_nonzero _ _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, M - Lr, by omega, ?_, by simp; omega⟩
    have : (-(H : Int) + Lq + 1).natAbs = H - Lq - 1 := by omega
    simp only [this, e2, Y]; omega
  · have hs : st = (-(H : Int) - Lq, false) := by
      simp (disch := omega) only [st, stickyP, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignP_nonzero _ _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, 0, hM, ?_, by simp⟩
    have : (-(H : Int) - Lq).natAbs = H + Lq := by omega
    simp only [this, e3, Y]; omega
  · have hs : st = (-(H : Int) - Lq, true) := by
      simp (disch := omega) only [st, stickyP, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignP_nonzero _ _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, Lr, hLr, ?_, by simp [z]⟩
    have : (-(H : Int) - Lq).natAbs = H + Lq := by omega
    simp only [this, e3, Y]; omega

theorem big_ofP (P H Lq n : Nat) (hn : P + 2 ≤ n) (hH : 10 ^ (n - 1) ≤ H) (hL : Lq * 10 ^ (P + 3) < 10 ^ n) :
    10 ^ P + Lq + 1 ≤ H := by
  have e : 10 ^ n = 10 ^ (n - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
  have a : 10 ^ P * 10 ≤ 10 ^ (n - 1) := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have b : Lq * 1000 ≤ Lq * 10 ^ (P + 3) := by
    apply Nat.mul_le_mul_left
    rw [Nat.pow_add]
    have := pow10_posA P
    have : 10 ^ 3 = 1000 := by decide
    omega
  rw [e] at hL
  generalize 10 ^ (n - 1) = A at *
  generalize 10 ^ P = X at *
  generalize Lq * 10 ^ (P + 3) = Z at *
  omega

theorem ndig_P1 (P n : Nat) (h : 10 ^ P ≤ n) : P + 1 ≤ ndig n := by
  apply Classical.byContradiction
  intro hn
  have := (lt_pow_iff n P (Nat.le_trans (one_le_pow10 P) h)).mpr (by omega)
  omega

theorem bounded_roundP (P : Nat) (m : Mode) (hs : Int) (hc : Nat) (he ls : Int) (lc : Nat) (le s1 s2 : Int)
    (hhs : hs = 1 ∨ hs = -1) (hls : ls = 1 ∨ ls = -1) (hc0 : hc ≠ 0) (lc0 : lc ≠ 0)
    (gap : adjP lc le + (P + 2) < adjP hc he) :
    let r := boundedP P m hs hc he ls lc le s1 s2
    let Y : Int := hs * hc * 10 ^ (he - min he le).toNat + ls * lc * 10 ^ (le - min he le).toNat
    Y ≠ 0 ∧ r.1 = sgn Y ∧ P + 1 ≤ ndig r.2.1 ∧
      ∃ k t : Nat, t < 10 ^ k ∧ Y.natAbs = r.2.1 * 10 ^ k + t ∧ min he le = r.2.2.1 - k ∧
        r.2.2.2 = decide (t ≠ 0) := by
  intro r Y
  unfold adjP at gap
  have nhc := ndig_pos hc
  have nlc := ndig_pos lc
  obtain ⟨k, hk⟩ : ∃ k : Nat, he - min he (adjP hc he - (P + 2) + 1) = k :=
    ⟨(he - min he (adjP hc he - (P + 2) + 1)).toNat, by omega⟩
  have hbase : min he (adjP hc he - (P + 2) + 1) = he - k := by omega
  have nH : ndig (hc * 10 ^ k) = ndig hc + k := ndig_mul hc k (by omega)
  have k36 : P + 2 ≤ ndig hc + k := by unfold adjP at hk; omega
  have hH := ndig_le (hc * 10 ^ k) (Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (pow10_posA k)))
  rw [nH] at hH
  have sH : scaleP hc he (he - k) = (hc * 10 ^ k, false) := by
    simp [scaleP, show he - (k : Int) ≤ he by omega, show (he - (he - k)).toNat = k by omega]
  by_cases A : he - k ≤ le
  · have k0 : k = 0 := by unfold adjP at hk; omega
    subst k0
    obtain ⟨j, hj⟩ : ∃ j : Nat, le - he = j := ⟨(le - he).toNat, by omega⟩
    have sL : scaleP lc le (he - (0 : Nat)) = (lc * 10 ^ j, false) := by
      simp [scaleP, show he ≤ le by omega, show (le - he).toNat = j by omega]
    have nL : ndig (lc * 10 ^ j) = ndig lc + j := ndig_mul lc j (by omega)
    have lL : lc * 10 ^ j * 10 ^ (P + 3) < 10 ^ (ndig hc + 0) := by
      have := ndig_lt (lc * 10 ^ j)
      rw [nL] at this
      have := Nat.mul_lt_mul_of_pos_right this (pow10_posA (P + 3))
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    have big := big_ofP P (hc * 10 ^ 0) (lc * 10 ^ j) (ndig hc + 0) k36 hH lL
    obtain ⟨Y0, sgnY, absY, t, ht, hY, hst⟩ := sticky_arithP m hs ls hhs hls (10 ^ P) (hc * 10 ^ 0)
      (lc * 10 ^ j) 0 1 (pow10_posA P) (by omega) (by omega) big s1 s2
    have hr : r = (addSignP m s1 s2 (stickyP (hs * ((hc * 10 ^ 0 : Nat) : Int) + ls * ((lc * 10 ^ j : Nat) : Int))
          ls (decide ((0 : Nat) ≠ 0))).1,
        (stickyP (hs * ((hc * 10 ^ 0 : Nat) : Int) + ls * ((lc * 10 ^ j : Nat) : Int)) ls
          (decide ((0 : Nat) ≠ 0))).1.natAbs, he - (0 : Nat),
        (stickyP (hs * ((hc * 10 ^ 0 : Nat) : Int) + ls * ((lc * 10 ^ j : Nat) : Int)) ls
          (decide ((0 : Nat) ≠ 0))).2) := by
      simp only [r, boundedP, hbase, sH, sL]; simp
    have hYY : Y = hs * ((hc * 10 ^ 0 * 1 : Nat) : Int) + ls * (((lc * 10 ^ j * 1 : Nat) : Int) + ((0 : Nat) : Int)) := by
      simp only [Y, show min he le = he by omega, Int.sub_self, Int.toNat_zero, Int.pow_zero,
        show (le - he).toNat = j by omega]
      push_cast
      simp [Int.mul_assoc]
    rw [hr, hYY]
    exact ⟨Y0, sgnY, ndig_P1 _ _ absY, 0, t, ht, by simpa using hY, by simp; omega, hst⟩
  · obtain ⟨j, hj⟩ : ∃ j : Nat, he - k - le = j := ⟨(he - k - le).toNat, by omega⟩
    have j1 : 1 ≤ j := by omega
    have pj := pow10_posA j
    have sL : scaleP lc le (he - k) = (lc / 10 ^ j, decide (lc % 10 ^ j ≠ 0)) := by
      unfold scaleP
      rw [ite_f A, show (he - k - le).toNat = j by omega]
      by_cases small : ndig lc ≤ j
      · have lt : lc < 10 ^ j := Nat.lt_of_lt_of_le (ndig_lt lc) (Nat.pow_le_pow_right (by omega) small)
        rw [ite_t small, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
        simp [lc0]
      · rw [ite_f small]
    have lL : lc / 10 ^ j * 10 ^ (P + 3) < 10 ^ (ndig hc + k) := by
      have a : lc / 10 ^ j * 10 ^ j ≤ lc := Nat.div_mul_le_self _ _
      have b := ndig_lt lc
      have c : 10 ^ (ndig lc + (P + 3)) ≤ 10 ^ (ndig hc + k + j) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_add 10 (ndig lc) (P + 3), Nat.pow_add 10 (ndig hc + k) j] at c
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ j)
      calc lc / 10 ^ j * 10 ^ (P + 3) * 10 ^ j = lc / 10 ^ j * 10 ^ j * 10 ^ (P + 3) := by
            rw [Nat.mul_assoc, Nat.mul_comm (10 ^ (P + 3)), ← Nat.mul_assoc]
        _ ≤ lc * 10 ^ (P + 3) := Nat.mul_le_mul_right _ a
        _ < 10 ^ ndig lc * 10 ^ (P + 3) := Nat.mul_lt_mul_of_pos_right b (pow10_posA (P + 3))
        _ ≤ _ := c
    have big := big_ofP P (hc * 10 ^ k) (lc / 10 ^ j) (ndig hc + k) k36 hH lL
    obtain ⟨Y0, sgnY, absY, t, ht, hY, hst⟩ := sticky_arithP m hs ls hhs hls (10 ^ P) (hc * 10 ^ k)
      (lc / 10 ^ j) (lc % 10 ^ j) (10 ^ j) (pow10_posA P) pj (Nat.mod_lt _ pj) big s1 s2
    have hr : r = (addSignP m s1 s2 (stickyP (hs * ((hc * 10 ^ k : Nat) : Int) + ls * ((lc / 10 ^ j : Nat) : Int))
          ls (decide (lc % 10 ^ j ≠ 0))).1,
        (stickyP (hs * ((hc * 10 ^ k : Nat) : Int) + ls * ((lc / 10 ^ j : Nat) : Int)) ls
          (decide (lc % 10 ^ j ≠ 0))).1.natAbs, he - k,
        (stickyP (hs * ((hc * 10 ^ k : Nat) : Int) + ls * ((lc / 10 ^ j : Nat) : Int)) ls
          (decide (lc % 10 ^ j ≠ 0))).2) := by
      simp only [r, boundedP, hbase, sH, sL]
    have hYY : Y = hs * ((hc * 10 ^ k * 10 ^ j : Nat) : Int) +
        ls * (((lc / 10 ^ j * 10 ^ j : Nat) : Int) + ((lc % 10 ^ j : Nat) : Int)) := by
      have l1 : ((lc / 10 ^ j * 10 ^ j : Nat) : Int) + ((lc % 10 ^ j : Nat) : Int) = lc := by
        exact_mod_cast Nat.div_add_mod' lc (10 ^ j)
      rw [l1]
      simp only [Y, show min he le = le by omega, Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one,
        show (he - le).toNat = k + j by omega]
      push_cast
      simp [Int.mul_assoc, Int.pow_add]
    rw [hr, hYY]
    exact ⟨Y0, sgnY, ndig_P1 _ _ absY, j, t, ht, hY, by simp; omega, hst⟩

end DecimalLaws
