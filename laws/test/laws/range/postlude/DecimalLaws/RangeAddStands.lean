module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.RangeLawsTest
public import DecimalLaws.RangeAddRound
public import DecimalLaws.RangeModel
public import DecimalLaws.Pow10

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The operand and sticky bit `add/2` passes the default context for two finite
decimals stand for their exact sum at the smaller exponent, with the sign
`add_expected/2` gives it (`addMP_stands`): half up rounding gives a zero sum
the sign `add_expected/2` does (`addSignP_half`), and every path of `addMP`
passes the exact sum, the exact sum with zeros appended below more than 34
digits, or the bounded path's operand followed by digits its sticky bit stands
for. `add_expected/2` is `fit/1` of that exact sum (`add_expected_spec`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.RangeLawsTest Elixir.DecimalLaws

/-- The sign of the exact sum as `add_expected/2` gives it: a zero sum is
negative only when both operands are. -/
def addS (s1 s2 X : Int) : Int := if X = 0 then (if s1 = -1 ∧ s2 = -1 then -1 else 1) else sgn X

theorem addSignP_half (s1 s2 x : Int) : addSignP .half_up s1 s2 x = addS s1 s2 x := by
  unfold addSignP addS sgn
  by_cases p : 0 < x
  · simp [p]; omega
  · by_cases n : x < 0
    · simp [p, n]; omega
    · have z : x = 0 := by omega
      simp [z]

theorem addS_nonzero (s1 s2 x : Int) (h : x ≠ 0) : addS s1 s2 x = sgn x := by
  simp [addS, h]

theorem stands_exactR (r : Int × Nat × Int × Bool) (s : Int) (N : Nat) (e : Int) (h1 : r.1 = s) (h2 : r.2.1 = N)
    (h3 : r.2.2.1 = e) (h4 : r.2.2.2 = false) : Stands r s N e :=
  ⟨h1, 0, 0, by simp, by simp [h2], by simp [h3], by simp [h4], by simp⟩

theorem stands_tailR (r : Int × Nat × Int × Bool) (s : Int) (N : Nat) (e : Int) (h1 : r.1 = s) (k t : Nat)
    (ht : t < 10 ^ k) (hA : N = r.2.1 * 10 ^ k + t) (he : e = r.2.2.1 - k) (hs : r.2.2.2 = decide (t ≠ 0))
    (hn : 34 < ndig r.2.1) : Stands r s N e :=
  ⟨h1, k, t, ht, hA, he, hs, fun _ => hn⟩

theorem zero_stands (ze s : Int) (c : Nat) (e : Int) (c0 : c ≠ 0) :
    Stands ((zeroP 34 ze s c e).1, (zeroP 34 ze s c e).2.1, (zeroP 34 ze s c e).2.2, false) s
      (c * 10 ^ (e - min ze e).toNat) (min ze e) := by
  unfold zeroP
  by_cases z1 : e ≤ ze
  · simp only [z1, ite_true]
    apply stands_exactR _ _ _ _ rfl
    · show c = _; rw [show (e - min ze e).toNat = 0 by omega]; simp
    · show e = min ze e; omega
    · rfl
  · by_cases z2 : ((34 : Nat) : Int) + 2 < e - ze
    · simp only [z1, z2, ite_true, ite_false]
      obtain ⟨k, hk⟩ : ∃ k : Nat, e - min e (adjP c e - (((34 : Nat) : Int) + 2) + 1) = k :=
        ⟨(e - min e (adjP c e - (((34 : Nat) : Int) + 2) + 1)).toNat, by omega⟩
      have nc := ndig_pos c
      have sc : (scaleP c e (min e (adjP c e - (((34 : Nat) : Int) + 2) + 1))).1 = c * 10 ^ k := by
        unfold scaleP
        rw [ite_t (Int.min_le_left _ _), show (e - min e (adjP c e - (((34 : Nat) : Int) + 2) + 1)).toNat = k by omega]
      obtain ⟨j, hj⟩ : ∃ j : Nat, min e (adjP c e - (((34 : Nat) : Int) + 2) + 1) - ze = j :=
        ⟨(min e (adjP c e - (((34 : Nat) : Int) + 2) + 1) - ze).toNat, by unfold adjP; omega⟩
      apply stands_tailR _ _ _ _ rfl j 0 (pow10_posA j)
      · simp only [sc, Nat.add_zero, ← Nat.pow_add, Nat.mul_assoc]
        congr 2; omega
      · simp only; omega
      · simp
      · simp only [sc, ndig_mul c k (by omega)]; unfold adjP at hk; omega
    · simp only [z1, z2, ite_false]
      apply stands_exactR _ _ _ _ rfl
      · show c * 10 ^ (e - ze).toNat = _; congr 2; omega
      · show ze = min ze e; omega
      · rfl

theorem zero_abs (s : Int) (c n : Nat) (hs : s = 1 ∨ s = -1) (c0 : c ≠ 0) :
    (s * c * 10 ^ n).natAbs = c * 10 ^ n ∧ s * c * 10 ^ n ≠ 0 ∧ sgn (s * c * 10 ^ n) = s := by
  have ab : (s * c * 10 ^ n).natAbs = c * 10 ^ n := by
    rcases hs with rfl | rfl <;> simp [Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨ab, ?_, ?_⟩
  · rw [Ne, ← Int.natAbs_eq_zero, ab]; exact Nat.mul_ne_zero c0 (Nat.pos_iff_ne_zero.mp (pow10_posA _))
  · have := pow10_posA n
    have : (0 : Int) < (c : Int) * 10 ^ n := Int.mul_pos (by omega) (by exact_mod_cast this)
    unfold sgn
    rw [Int.mul_assoc]
    rcases hs with rfl | rfl
    · rw [Int.one_mul, ite_f (by omega)]
    · rw [Int.neg_one_mul, ite_t (by omega)]

theorem addMP_stands (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    Stands (addMP 34 .half_up s1 c1 e1 s2 c2 e2) (addS s1 s2 (exactXP s1 c1 e1 s2 c2 e2))
      (exactXP s1 c1 e1 s2 c2 e2).natAbs (min e1 e2) := by
  unfold addMP
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2
    rw [ite_t ⟨rfl, rfl⟩]
    have hx : exactXP s1 0 e1 s2 0 e2 = 0 := by simp [exactXP]
    rw [hx, addSignP_half]
    exact stands_exact _ _ _
  · subst z1
    rw [ite_f (by simp [z2]), ite_t rfl]
    have hx : exactXP s1 0 e1 s2 c2 e2 = s2 * c2 * 10 ^ (e2 - min e1 e2).toNat := by simp [exactXP]
    obtain ⟨ab, nz, sg⟩ := zero_abs s2 c2 (e2 - min e1 e2).toNat hs2 z2
    rw [hx, addS_nonzero _ _ _ nz, sg, ab]
    exact zero_stands e1 s2 c2 e2 z2
  · subst z2
    rw [ite_f (by simp [z1]), ite_f z1, ite_t rfl]
    have hx : exactXP s1 c1 e1 s2 0 e2 = s1 * c1 * 10 ^ (e1 - min e2 e1).toNat := by
      simp [exactXP, Int.min_comm]
    obtain ⟨ab, nz, sg⟩ := zero_abs s1 c1 (e1 - min e2 e1).toNat hs1 z1
    rw [hx, addS_nonzero _ _ _ nz, sg, ab, Int.min_comm e1 e2]
    exact zero_stands e2 s1 c1 e1 z1
  · rw [ite_f (by simp [z1]), ite_f z1, ite_f z2]
    by_cases ee : e1 = e2
    · subst ee
      rw [ite_t rfl]
      have hx : exactXP s1 c1 e1 s2 c2 e1 = s1 * c1 + s2 * c2 := by simp [exactXP]
      rw [hx, addSignP_half]
      exact stands_exactR _ _ _ _ rfl rfl (by simp) rfl
    · rw [ite_f ee]
      by_cases gap : ((34 : Nat) : Int) + 2 < ((adjP c1 e1 - adjP c2 e2).natAbs : Int)
      · rw [ite_t gap]
        by_cases o : adjP c2 e2 ≤ adjP c1 e1
        · rw [ite_t o]
          obtain ⟨Y0, h1, hn, k, t, ht, hA, he, hst⟩ :=
            bounded_roundP 34 .half_up s1 c1 e1 s2 c2 e2 s1 s2 hs1 hs2 z1 z2 (by omega)
          have hY : s1 * c1 * 10 ^ (e1 - min e1 e2).toNat + s2 * c2 * 10 ^ (e2 - min e1 e2).toNat =
              exactXP s1 c1 e1 s2 c2 e2 := rfl
          rw [hY] at Y0 h1 hA
          rw [addS_nonzero _ _ _ Y0]
          exact stands_tailR _ _ _ _ h1 k t ht hA he hst (by omega)
        · rw [ite_f o]
          obtain ⟨Y0, h1, hn, k, t, ht, hA, he, hst⟩ :=
            bounded_roundP 34 .half_up s2 c2 e2 s1 c1 e1 s1 s2 hs2 hs1 z2 z1 (by omega)
          have hY : s2 * c2 * 10 ^ (e2 - min e2 e1).toNat + s1 * c1 * 10 ^ (e1 - min e2 e1).toNat =
              exactXP s1 c1 e1 s2 c2 e2 := by
            unfold exactXP; rw [Int.min_comm]; omega
          rw [hY] at Y0 h1 hA
          rw [Int.min_comm] at he
          rw [addS_nonzero _ _ _ Y0]
          exact stands_tailR _ _ _ _ h1 k t ht hA he hst (by omega)
      · rw [ite_f gap]
        have hx : s1 * (alignP c1 e1 c2 e2).1 + s2 * (alignP c1 e1 c2 e2).2 = exactXP s1 c1 e1 s2 c2 e2 := by
          unfold alignP exactXP
          by_cases h : e2 < e1
          · simp only [h, ite_true, show min e1 e2 = e2 by omega, Int.sub_self, Int.toNat_zero, Int.pow_zero,
              Int.mul_one]
            push_cast; simp [Int.mul_assoc]
          · simp only [h, ite_false, show min e1 e2 = e1 by omega, Int.sub_self, Int.toNat_zero, Int.pow_zero,
              Int.mul_one]
            push_cast; simp [Int.mul_assoc]
        rw [hx, addSignP_half]
        exact stands_exactR _ _ _ _ rfl rfl rfl rfl

theorem add_expected_spec (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    «add_expected/2» (.tuple #[.integer s1, .integer c1, .integer e1])
        (.tuple #[.integer s2, .integer c2, .integer e2]) =
      «fit/1» (.tuple #[.integer (addS s1 s2 (exactXP s1 c1 e1 s2 c2 e2)),
        .integer (exactXP s1 c1 e1 s2 c2 e2).natAbs, .integer (min e1 e2)]) := by
  rw [«add_expected/2»]
  have p1 : e1 - min e1 e2 = (((e1 - min e1 e2).toNat : Nat) : Int) := by omega
  have p2 : e2 - min e1 e2 = (((e2 - min e1 e2).toNat : Nat) : Int) := by omega
  simp only [min_int, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
  rw [p1, p2, test_pow10, test_pow10]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»]
  unfold exactXP addS
  generalize s1 * c1 * 10 ^ (e1 - min e1 e2).toNat + s2 * c2 * 10 ^ (e2 - min e1 e2).toNat = v
  split
  · rename_i heq; simp at heq; subst heq
    simp only [cmp_eq, andAlso_bool, ite_true, Lynx.Except.ok_bind]
    by_cases b : s1 = -1 ∧ s2 = -1
    · obtain ⟨rfl, rfl⟩ := b; simp
    · have : (decide (s1 = -1) && decide (s2 = -1)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [this, b]
  · rename_i hne
    have v0 : v ≠ 0 := fun h => hne (by rw [h])
    simp only [v0, ite_false, Lynx.Except.guard_ok, cmp_lt, sgn]
    by_cases n : v < 0
    · simp [n]
      congr; omega
    · simp [n]
      congr; omega

end DecimalLaws
