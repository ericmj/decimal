module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Add
public import DecimalLaws.Rounded

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`add/2` rounds the exact sum of two finite decimals as `rounded/1` does. Every
path of `addM` but the bounded one passes the context the exact sum, or the
exact sum with zeros appended below 36 or more digits. The bounded path drops
the low operand's digits below the working exponent and keeps a sticky digit:
the exact sum is the operand it passes the context followed by some digits
below the 35 or more it keeps, which half up rounding to 34 digits never reads
(`rnd_tail`).
-/

namespace DecimalLaws

/-- The exact sum of two finite decimals at the smaller exponent, as `exact_sum/2`
computes it. -/
def exactX (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) : Int :=
  s1 * c1 * 10 ^ (e1 - min e1 e2).toNat + s2 * c2 * 10 ^ (e2 - min e1 e2).toNat

theorem addSignM_nonzero (s1 s2 x : Int) (h : x ≠ 0) : addSignM s1 s2 x = sgn x := by
  unfold addSignM sgn
  by_cases p : 0 < x
  · simp [p]; omega
  · have n : x < 0 := by omega
    simp [p, n]

/-- The sticky digit: the operand `add_bounded/3` builds from the high part `H`
and the low part `Lq * M + Lr`, followed by some digits, is the exact sum. -/
theorem sticky_arith (hs ls : Int) (hhs : hs = 1 ∨ hs = -1) (hls : ls = 1 ∨ ls = -1) (H Lq Lr M : Nat)
    (hM : 0 < M) (hLr : Lr < M) (big : 10 ^ 34 + Lq + 1 ≤ H) (s1 s2 : Int) :
    let st := stickyM (hs * H + ls * Lq) ls (decide (Lr ≠ 0))
    let Y : Int := hs * ((H * M : Nat) : Int) + ls * ((Lq * M : Nat) + Lr : Int)
    Y ≠ 0 ∧ addSignM s1 s2 st.1 = sgn Y ∧ 10 ^ 34 ≤ st.1.natAbs ∧
      ∃ t : Nat, t < M ∧ Y.natAbs = st.1.natAbs * M + t := by
  intro st Y
  have e1 : (H - Lq) * M = H * M - Lq * M := Nat.sub_mul _ _ _
  have e2 : (H - Lq - 1) * M = H * M - Lq * M - M := by rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
  have e3 : (H + Lq) * M = H * M + Lq * M := Nat.add_mul _ _ _
  have hQ : Lq * M + 2 * M ≤ H * M := by
    have := Nat.mul_le_mul_right M (show Lq + 2 ≤ H by omega)
    rw [Nat.add_mul] at this; omega
  have ipos (x : Int) (h : 0 < x) : intSign x = 1 := by unfold intSign; simp [h]
  have ineg (x : Int) (h : x < 0) : intSign x = -1 := by
    unfold intSign; simp [h]; omega
  rcases hhs with rfl | rfl <;> rcases hls with rfl | rfl <;> by_cases z : Lr = 0
  · have hs : st = ((H : Int) + Lq, false) := by
      simp (disch := omega) only [st, stickyM, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignM_nonzero _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by simp; omega, 0, hM, ?_⟩
    have : ((H : Int) + Lq).natAbs = H + Lq := by omega
    simp only [this, e3, Y]; omega
  · have hs : st = ((H : Int) + Lq, true) := by
      simp (disch := omega) only [st, stickyM, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignM_nonzero _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by simp; omega, Lr, hLr, ?_⟩
    have : ((H : Int) + Lq).natAbs = H + Lq := by omega
    simp only [this, e3, Y]; omega
  · have hs : st = ((H : Int) - Lq, false) := by
      simp (disch := omega) only [st, stickyM, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignM_nonzero _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, 0, hM, ?_⟩
    have : ((H : Int) - Lq).natAbs = H - Lq := by omega
    simp only [this, e1, Y]; omega
  · have hs : st = ((H : Int) - Lq - 1, true) := by
      simp (disch := omega) only [st, stickyM, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignM_nonzero _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, M - Lr, by omega, ?_⟩
    have : ((H : Int) - Lq - 1).natAbs = H - Lq - 1 := by omega
    simp only [this, e2, Y]; omega
  · have hs : st = (-(H : Int) + Lq, false) := by
      simp (disch := omega) only [st, stickyM, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignM_nonzero _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, 0, hM, ?_⟩
    have : (-(H : Int) + Lq).natAbs = H - Lq := by omega
    simp only [this, e1, Y]; omega
  · have hs : st = (-(H : Int) + Lq + 1, true) := by
      simp (disch := omega) only [st, stickyM, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignM_nonzero _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, M - Lr, by omega, ?_⟩
    have : (-(H : Int) + Lq + 1).natAbs = H - Lq - 1 := by omega
    simp only [this, e2, Y]; omega
  · have hs : st = (-(H : Int) - Lq, false) := by
      simp (disch := omega) only [st, stickyM, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignM_nonzero _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, 0, hM, ?_⟩
    have : (-(H : Int) - Lq).natAbs = H + Lq := by omega
    simp only [this, e3, Y]; omega
  · have hs : st = (-(H : Int) - Lq, true) := by
      simp (disch := omega) only [st, stickyM, ipos, ineg]
      simp [z]; try omega
    rw [hs]
    refine ⟨by simp [Y]; omega, by rw [addSignM_nonzero _ _ _ (by omega)]; simp [Y, sgn]; omega,
      by omega, Lr, hLr, ?_⟩
    have : (-(H : Int) - Lq).natAbs = H + Lq := by omega
    simp only [this, e3, Y]; omega

theorem big_of (H Lq n : Nat) (hn : 36 ≤ n) (hH : 10 ^ (n - 1) ≤ H) (hL : Lq * 10 ^ 37 < 10 ^ n) :
    10 ^ 34 + Lq + 1 ≤ H := by
  have e : 10 ^ n = 10 ^ (n - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
  have a : 10 ^ 35 ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [e] at hL
  simp only [Nat.reducePow] at hL a ⊢
  omega

theorem ndig_35 (n : Nat) (h : 10 ^ 34 ≤ n) : 35 ≤ ndig n := by
  apply Classical.byContradiction
  intro hn
  have := (lt_pow_iff n 34 (Nat.le_trans (one_le_pow10 34) h)).mpr (by omega)
  omega

theorem bounded_round (hs : Int) (hc : Nat) (he ls : Int) (lc : Nat) (le s1 s2 : Int) (hhs : hs = 1 ∨ hs = -1)
    (hls : ls = 1 ∨ ls = -1) (hc0 : hc ≠ 0) (lc0 : lc ≠ 0) (gap : adjE lc le + 36 < adjE hc he) :
    let r := boundedM hs hc he ls lc le s1 s2
    let Y : Int := hs * hc * 10 ^ (he - min he le).toNat + ls * lc * 10 ^ (le - min he le).toNat
    Y ≠ 0 ∧ r.1 = sgn Y ∧ 35 ≤ ndig r.2.1 ∧
      ∃ m t : Nat, t < 10 ^ m ∧ Y.natAbs = r.2.1 * 10 ^ m + t ∧ min he le = r.2.2.1 - m := by
  intro r Y
  unfold adjE at gap
  have nhc := ndig_pos hc
  have nlc := ndig_pos lc
  obtain ⟨k, hk⟩ : ∃ k : Nat, he - min he (adjE hc he - 36 + 1) = k :=
    ⟨(he - min he (adjE hc he - 36 + 1)).toNat, by omega⟩
  have hbase : min he (adjE hc he - 36 + 1) = he - k := by omega
  have nH : ndig (hc * 10 ^ k) = ndig hc + k := ndig_mul hc k (by omega)
  have k36 : 36 ≤ ndig hc + k := by unfold adjE at hk; omega
  have hH := ndig_le (hc * 10 ^ k) (Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (pow_pos10 k)))
  rw [nH] at hH
  have sH : scaleM hc he (he - k) = (hc * 10 ^ k, false) := by
    simp [scaleM, show he - (k : Int) ≤ he by omega, show (he - (he - k)).toNat = k by omega]
  have st0 (S l : Int) : stickyM S l (decide ((0 : Nat) ≠ 0)) = (S, false) := by simp [stickyM]
  by_cases A : he - k ≤ le
  · have k0 : k = 0 := by unfold adjE at hk; omega
    subst k0
    obtain ⟨j, hj⟩ : ∃ j : Nat, le - he = j := ⟨(le - he).toNat, by omega⟩
    have sL : scaleM lc le (he - (0 : Nat)) = (lc * 10 ^ j, false) := by
      simp [scaleM, show he ≤ le by omega, show (le - he).toNat = j by omega]
    have nL : ndig (lc * 10 ^ j) = ndig lc + j := ndig_mul lc j (by omega)
    have lL : lc * 10 ^ j * 10 ^ 37 < 10 ^ (ndig hc + 0) := by
      have := ndig_lt (lc * 10 ^ j)
      rw [nL] at this
      have := Nat.mul_lt_mul_of_pos_right this (pow_pos10 37)
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    have big := big_of (hc * 10 ^ 0) (lc * 10 ^ j) (ndig hc + 0) k36 hH lL
    obtain ⟨Y0, sgnY, absY, t, ht, hY⟩ := sticky_arith hs ls hhs hls (hc * 10 ^ 0) (lc * 10 ^ j) 0 1
      (by omega) (by omega) big s1 s2
    rw [st0] at sgnY absY hY
    have hr : r = (addSignM s1 s2 (hs * ((hc * 10 ^ 0 : Nat) : Int) + ls * ((lc * 10 ^ j : Nat) : Int)),
        (hs * ((hc * 10 ^ 0 : Nat) : Int) + ls * ((lc * 10 ^ j : Nat) : Int)).natAbs, he - (0 : Nat),
        false) := by
      simp only [r, boundedM, hbase, sH, sL, stickyM, Bool.false_eq_true, ite_false]
    have hYY : Y = hs * ((hc * 10 ^ 0 * 1 : Nat) : Int) + ls * (((lc * 10 ^ j * 1 : Nat) : Int) + ((0 : Nat) : Int)) := by
      simp only [Y, show min he le = he by omega, Int.sub_self, Int.toNat_zero, Int.pow_zero,
        show (le - he).toNat = j by omega]
      push_cast
      simp [Int.mul_assoc]
    rw [hr, hYY]
    exact ⟨Y0, sgnY, ndig_35 _ absY, 0, t, ht, by simpa using hY, by simp; omega⟩
  · obtain ⟨m, hm⟩ : ∃ m : Nat, he - k - le = m := ⟨(he - k - le).toNat, by omega⟩
    have m1 : 1 ≤ m := by omega
    have pm := pow_pos10 m
    have sL : scaleM lc le (he - k) = (lc / 10 ^ m, decide (lc % 10 ^ m ≠ 0)) := by
      unfold scaleM
      rw [ite_f A, show (he - k - le).toNat = m by omega]
      by_cases small : ndig lc ≤ m
      · have lt : lc < 10 ^ m := Nat.lt_of_lt_of_le (ndig_lt lc) (Nat.pow_le_pow_right (by omega) small)
        rw [ite_t small, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
        simp [lc0]
      · rw [ite_f small]
    have lL : lc / 10 ^ m * 10 ^ 37 < 10 ^ (ndig hc + k) := by
      have a : lc / 10 ^ m * 10 ^ m ≤ lc := Nat.div_mul_le_self _ _
      have b := ndig_lt lc
      have c : 10 ^ (ndig lc + 37) ≤ 10 ^ (ndig hc + k + m) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_add, Nat.pow_add] at c
      apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ m)
      calc lc / 10 ^ m * 10 ^ 37 * 10 ^ m = lc / 10 ^ m * 10 ^ m * 10 ^ 37 := by
            rw [Nat.mul_assoc, Nat.mul_comm (10 ^ 37), ← Nat.mul_assoc]
        _ ≤ lc * 10 ^ 37 := Nat.mul_le_mul_right _ a
        _ < 10 ^ ndig lc * 10 ^ 37 := Nat.mul_lt_mul_of_pos_right b (pow_pos10 37)
        _ ≤ _ := c
    have big := big_of (hc * 10 ^ k) (lc / 10 ^ m) (ndig hc + k) k36 hH lL
    obtain ⟨Y0, sgnY, absY, t, ht, hY⟩ := sticky_arith hs ls hhs hls (hc * 10 ^ k) (lc / 10 ^ m)
      (lc % 10 ^ m) (10 ^ m) pm (Nat.mod_lt _ pm) big s1 s2
    have hr : r = (addSignM s1 s2 (stickyM (hs * ((hc * 10 ^ k : Nat) : Int) + ls * ((lc / 10 ^ m : Nat) : Int)) ls
        (decide (lc % 10 ^ m ≠ 0))).1,
        (stickyM (hs * ((hc * 10 ^ k : Nat) : Int) + ls * ((lc / 10 ^ m : Nat) : Int)) ls
          (decide (lc % 10 ^ m ≠ 0))).1.natAbs, he - k,
        (stickyM (hs * ((hc * 10 ^ k : Nat) : Int) + ls * ((lc / 10 ^ m : Nat) : Int)) ls
          (decide (lc % 10 ^ m ≠ 0))).2) := by
      simp only [r, boundedM, hbase, sH, sL]
    have hYY : Y = hs * ((hc * 10 ^ k * 10 ^ m : Nat) : Int) +
        ls * (((lc / 10 ^ m * 10 ^ m : Nat) : Int) + ((lc % 10 ^ m : Nat) : Int)) := by
      have l1 : ((lc / 10 ^ m * 10 ^ m : Nat) : Int) + ((lc % 10 ^ m : Nat) : Int) = lc := by
        exact_mod_cast Nat.div_add_mod' lc (10 ^ m)
      rw [l1]
      simp only [Y, show min he le = le by omega, Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one,
        show (he - le).toNat = k + m by omega]
      push_cast
      simp [Int.mul_assoc, Int.pow_add]
    rw [hr, hYY]
    exact ⟨Y0, sgnY, ndig_35 _ absY, m, t, ht, hY, by simp; omega⟩

/-- The operand and sticky bit `r` that `add/2` passes to the context round, under
the default context, to `rounded/1` of the exact sum `X` at exponent `e`. -/
def RoundsTo (r : Int × Nat × Int × Bool) (X e : Int) : Prop :=
  r.2.1 ≠ 0 ∧ (r.2.2.2 = true → 35 ≤ ndig r.2.1) ∧ rnd r.1 r.2.1 r.2.2.1 = rnd (sgn X) X.natAbs e

theorem roundsTo_exact (r : Int × Nat × Int × Bool) (X e : Int) (hX : X ≠ 0) (h1 : r.1 = sgn X)
    (h2 : r.2.1 = X.natAbs) (h3 : r.2.2.1 = e) (h4 : r.2.2.2 = false) : RoundsTo r X e := by
  refine ⟨by omega, by simp [h4], ?_⟩
  rw [h1, h2, h3]

theorem roundsTo_tail (r : Int × Nat × Int × Bool) (X e : Int) (h1 : r.1 = sgn X) (m t : Nat) (ht : t < 10 ^ m)
    (hA : X.natAbs = r.2.1 * 10 ^ m + t) (he : e = r.2.2.1 - m) (hn : 35 ≤ ndig r.2.1) : RoundsTo r X e := by
  have r1 : 1 ≤ r.2.1 := by
    apply Classical.byContradiction; intro h
    have : r.2.1 = 0 := by omega
    rw [this] at hn
    have : ndig 0 = 1 := by rw [ndig]; simp
    omega
  refine ⟨by omega, fun _ => hn, ?_⟩
  rw [h1, hA, he, rnd_tail _ _ _ _ _ r1 (by omega) ht (fun _ => hn)]

theorem zero_round (ze s : Int) (c : Nat) (e : Int) (hs : s = 1 ∨ s = -1) (c0 : c ≠ 0) :
    RoundsTo ((zeroM ze s c e).1, (zeroM ze s c e).2.1, (zeroM ze s c e).2.2, false)
      (s * c * 10 ^ (e - min ze e).toNat) (min ze e) := by
  have pos := Nat.pos_of_ne_zero c0
  have ab : (s * c * 10 ^ (e - min ze e).toNat).natAbs = c * 10 ^ (e - min ze e).toNat := by
    rcases hs with rfl | rfl <;> simp [Int.natAbs_mul, Int.natAbs_pow]
  have sg : sgn (s * c * 10 ^ (e - min ze e).toNat) = s := by
    have := pow_pos10 (e - min ze e).toNat
    have : (0 : Int) < (c : Int) * 10 ^ (e - min ze e).toNat := Int.mul_pos (by omega) (by exact_mod_cast this)
    unfold sgn
    rw [Int.mul_assoc]
    rcases hs with rfl | rfl
    · rw [Int.one_mul, ite_f (by omega)]
    · rw [Int.neg_one_mul, ite_t (by omega)]
  have nz : s * c * 10 ^ (e - min ze e).toNat ≠ 0 := by
    rw [Ne, ← Int.natAbs_eq_zero, ab]; exact Nat.mul_ne_zero c0 (Nat.pos_iff_ne_zero.mp (pow_pos10 _))
  unfold zeroM
  by_cases z1 : e ≤ ze
  · simp only [z1, ite_true]
    apply roundsTo_exact _ _ _ nz sg.symm
    · rw [ab, show (e - min ze e).toNat = 0 by omega]; simp
    · simp; omega
    · rfl
  · by_cases z2 : 36 < e - ze
    · simp only [z1, z2, ite_true, ite_false]
      obtain ⟨k, hk⟩ : ∃ k : Nat, e - min e (adjE c e - 36 + 1) = k := ⟨(e - min e (adjE c e - 36 + 1)).toNat, by
        omega⟩
      have nc := ndig_pos c
      have sc : (scaleM c e (min e (adjE c e - 36 + 1))).1 = c * 10 ^ k := by
        simp [scaleM, Int.min_le_left, show (e - min e (adjE c e - 36 + 1)).toNat = k by omega]
      obtain ⟨m, hm⟩ : ∃ m : Nat, min e (adjE c e - 36 + 1) - ze = m := ⟨(min e (adjE c e - 36 + 1) - ze).toNat, by
        unfold adjE; omega⟩
      apply roundsTo_tail _ _ _ sg.symm m 0 (pow_pos10 m)
      · simp only [ab, sc, Nat.add_zero, ← Nat.pow_add, Nat.mul_assoc]
        congr 2; omega
      · simp only; omega
      · simp only [sc, ndig_mul c k (by omega)]; unfold adjE at hk; omega
    · simp only [z1, z2, ite_false]
      apply roundsTo_exact _ _ _ nz sg.symm
      · rw [ab]; show c * 10 ^ (e - ze).toNat = _; congr 2; omega
      · show ze = min ze e; omega
      · rfl

theorem addM_round (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) (hX : exactX s1 c1 e1 s2 c2 e2 ≠ 0) :
    RoundsTo (addM s1 c1 e1 s2 c2 e2) (exactX s1 c1 e1 s2 c2 e2) (min e1 e2) := by
  unfold addM
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2; exfalso; apply hX; simp [exactX]
  · subst z1
    rw [ite_f (by simp [z2]), ite_t rfl]
    have hx : exactX s1 0 e1 s2 c2 e2 = s2 * c2 * 10 ^ (e2 - min e1 e2).toNat := by simp [exactX]
    rw [hx]
    exact zero_round e1 s2 c2 e2 hs2 z2
  · subst z2
    rw [ite_f (by simp [z1]), ite_f z1, ite_t rfl]
    have hx : exactX s1 c1 e1 s2 0 e2 = s1 * c1 * 10 ^ (e1 - min e2 e1).toNat := by simp [exactX, Int.min_comm]
    rw [hx, Int.min_comm e1 e2]
    exact zero_round e2 s1 c1 e1 hs1 z1
  · rw [ite_f (by simp [z1]), ite_f z1, ite_f z2]
    by_cases ee : e1 = e2
    · subst ee
      rw [ite_t rfl]
      have hx : exactX s1 c1 e1 s2 c2 e1 = s1 * c1 + s2 * c2 := by simp [exactX]
      rw [hx] at hX ⊢
      exact roundsTo_exact _ _ _ hX (addSignM_nonzero _ _ _ hX) rfl (by simp) rfl
    · rw [ite_f ee]
      by_cases gap : 36 < (adjE c1 e1 - adjE c2 e2).natAbs
      · rw [ite_t gap]
        by_cases o : adjE c2 e2 ≤ adjE c1 e1
        · rw [ite_t o]
          obtain ⟨-, h1, hn, m, t, ht, hA, he⟩ := bounded_round s1 c1 e1 s2 c2 e2 s1 s2 hs1 hs2 z1 z2 (by omega)
          exact roundsTo_tail _ _ _ h1 m t ht hA he hn
        · rw [ite_f o]
          obtain ⟨-, h1, hn, m, t, ht, hA, he⟩ := bounded_round s2 c2 e2 s1 c1 e1 s1 s2 hs2 hs1 z2 z1 (by omega)
          have hY : s2 * c2 * 10 ^ (e2 - min e2 e1).toNat + s1 * c1 * 10 ^ (e1 - min e2 e1).toNat =
              exactX s1 c1 e1 s2 c2 e2 := by
            unfold exactX; rw [Int.min_comm]; omega
          rw [hY] at h1 hA
          rw [Int.min_comm] at he
          exact roundsTo_tail _ _ _ h1 m t ht hA he hn
      · rw [ite_f gap]
        have hx : s1 * (alignM c1 e1 c2 e2).1 + s2 * (alignM c1 e1 c2 e2).2 = exactX s1 c1 e1 s2 c2 e2 := by
          unfold alignM exactX
          by_cases h : e2 < e1
          · simp only [h, ite_true, show min e1 e2 = e2 by omega, Int.sub_self, Int.toNat_zero, Int.pow_zero,
              Int.mul_one]
            push_cast; simp [Int.mul_assoc]
          · simp only [h, ite_false, show min e1 e2 = e1 by omega, Int.sub_self, Int.toNat_zero, Int.pow_zero,
              Int.mul_one]
            push_cast; simp [Int.mul_assoc]
        rw [hx]
        exact roundsTo_exact _ _ _ hX (addSignM_nonzero _ _ _ hX) rfl rfl rfl

end DecimalLaws
