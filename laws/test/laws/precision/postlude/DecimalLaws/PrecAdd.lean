module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.PrecisionLawsTest
public import Erlang.program
public import DecimalLaws.PrecAddRound
public import DecimalLaws.PrecMult

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Under `Context.with/2` with any precision and rounding mode, `add/2` of two
finite decimals with a nonzero exact sum returns that sum rounded as
`rounded_to/3` does whenever that is normal (`add_precision`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.PrecisionLawsTest Elixir.DecimalLaws

theorem zero_roundP (P : Nat) (m : Mode) (hP : 1 ≤ P) (ze s : Int) (c : Nat) (e : Int) (hs : s = 1 ∨ s = -1)
    (c0 : c ≠ 0) :
    RoundsToP P m ((zeroP P ze s c e).1, (zeroP P ze s c e).2.1, (zeroP P ze s c e).2.2, false)
      (s * c * 10 ^ (e - min ze e).toNat) (min ze e) := by
  have pos := Nat.pos_of_ne_zero c0
  have ab : (s * c * 10 ^ (e - min ze e).toNat).natAbs = c * 10 ^ (e - min ze e).toNat := by
    rcases hs with rfl | rfl <;> simp [Int.natAbs_mul, Int.natAbs_pow]
  have sg : sgn (s * c * 10 ^ (e - min ze e).toNat) = s := by
    have := pow10_posA (e - min ze e).toNat
    have : (0 : Int) < (c : Int) * 10 ^ (e - min ze e).toNat := Int.mul_pos (by omega) (by exact_mod_cast this)
    unfold sgn
    rw [Int.mul_assoc]
    rcases hs with rfl | rfl
    · rw [Int.one_mul, ite_f (by omega)]
    · rw [Int.neg_one_mul, ite_t (by omega)]
  have nz : s * c * 10 ^ (e - min ze e).toNat ≠ 0 := by
    rw [Ne, ← Int.natAbs_eq_zero, ab]; exact Nat.mul_ne_zero c0 (Nat.pos_iff_ne_zero.mp (pow10_posA _))
  unfold zeroP
  by_cases z1 : e ≤ ze
  · simp only [z1, ite_true]
    apply roundsTo_exactP P m hP _ _ _ nz sg.symm
    · rw [ab, show (e - min ze e).toNat = 0 by omega]; simp
    · simp; omega
    · rfl
  · by_cases z2 : (P : Int) + 2 < e - ze
    · simp only [z1, z2, ite_true, ite_false]
      obtain ⟨k, hk⟩ : ∃ k : Nat, e - min e (adjP c e - (P + 2) + 1) = k :=
        ⟨(e - min e (adjP c e - (P + 2) + 1)).toNat, by omega⟩
      have nc := ndig_pos c
      have sc : (scaleP c e (min e (adjP c e - (P + 2) + 1))).1 = c * 10 ^ k := by
        simp [scaleP, Int.min_le_left, show (e - min e (adjP c e - (P + 2) + 1)).toNat = k by omega]
      obtain ⟨j, hj⟩ : ∃ j : Nat, min e (adjP c e - (P + 2) + 1) - ze = j :=
        ⟨(min e (adjP c e - (P + 2) + 1) - ze).toNat, by unfold adjP; omega⟩
      apply roundsTo_tailP P m hP _ _ _ sg.symm j 0 (pow10_posA j)
      · simp only [ab, sc, Nat.add_zero, ← Nat.pow_add, Nat.mul_assoc]
        congr 2; omega
      · simp only; omega
      · simp
      · simp only [sc, ndig_mul c k (by omega)]; unfold adjP at hk; omega
    · simp only [z1, z2, ite_false]
      apply roundsTo_exactP P m hP _ _ _ nz sg.symm
      · rw [ab]; show c * 10 ^ (e - ze).toNat = _; congr 2; omega
      · show ze = min ze e; omega
      · rfl

theorem addMP_round (P : Nat) (m : Mode) (hP : 1 ≤ P) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hX : exactXP s1 c1 e1 s2 c2 e2 ≠ 0) :
    RoundsToP P m (addMP P m s1 c1 e1 s2 c2 e2) (exactXP s1 c1 e1 s2 c2 e2) (min e1 e2) := by
  unfold addMP
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2; exfalso; apply hX; simp [exactXP]
  · subst z1
    rw [ite_f (by simp [z2]), ite_t rfl]
    have hx : exactXP s1 0 e1 s2 c2 e2 = s2 * c2 * 10 ^ (e2 - min e1 e2).toNat := by simp [exactXP]
    rw [hx]
    exact zero_roundP P m hP e1 s2 c2 e2 hs2 z2
  · subst z2
    rw [ite_f (by simp [z1]), ite_f z1, ite_t rfl]
    have hx : exactXP s1 c1 e1 s2 0 e2 = s1 * c1 * 10 ^ (e1 - min e2 e1).toNat := by
      simp [exactXP, Int.min_comm]
    rw [hx, Int.min_comm e1 e2]
    exact zero_roundP P m hP e2 s1 c1 e1 hs1 z1
  · rw [ite_f (by simp [z1]), ite_f z1, ite_f z2]
    by_cases ee : e1 = e2
    · subst ee
      rw [ite_t rfl]
      have hx : exactXP s1 c1 e1 s2 c2 e1 = s1 * c1 + s2 * c2 := by simp [exactXP]
      rw [hx] at hX ⊢
      exact roundsTo_exactP P m hP _ _ _ hX (addSignP_nonzero _ _ _ _ hX) rfl (by simp) rfl
    · rw [ite_f ee]
      by_cases gap : (P : Int) + 2 < ((adjP c1 e1 - adjP c2 e2).natAbs : Int)
      · rw [ite_t gap]
        by_cases o : adjP c2 e2 ≤ adjP c1 e1
        · rw [ite_t o]
          obtain ⟨-, h1, hn, k, t, ht, hA, he, hst⟩ :=
            bounded_roundP P m s1 c1 e1 s2 c2 e2 s1 s2 hs1 hs2 z1 z2 (by omega)
          exact roundsTo_tailP P m hP _ _ _ h1 k t ht hA he hst (by omega)
        · rw [ite_f o]
          obtain ⟨-, h1, hn, k, t, ht, hA, he, hst⟩ :=
            bounded_roundP P m s2 c2 e2 s1 c1 e1 s1 s2 hs2 hs1 z2 z1 (by omega)
          have hY : s2 * c2 * 10 ^ (e2 - min e2 e1).toNat + s1 * c1 * 10 ^ (e1 - min e2 e1).toNat =
              exactXP s1 c1 e1 s2 c2 e2 := by
            unfold exactXP; rw [Int.min_comm]; omega
          rw [hY] at h1 hA
          rw [Int.min_comm] at he
          exact roundsTo_tailP P m hP _ _ _ h1 k t ht hA he hst (by omega)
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
        rw [hx]
        exact roundsTo_exactP P m hP _ _ _ hX (addSignP_nonzero _ _ _ _ hX) rfl rfl rfl

theorem exact_sum_tupleP (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    «exact_sum/2» (.tuple #[.integer s1, .integer c1, .integer e1]) (.tuple #[.integer s2, .integer c2, .integer e2]) =
      if exactXP s1 c1 e1 s2 c2 e2 = 0 then .ok (.atom "zero")
      else .ok (.tuple #[.integer (sgn (exactXP s1 c1 e1 s2 c2 e2)), .integer (exactXP s1 c1 e1 s2 c2 e2).natAbs,
        .integer (min e1 e2)]) := by
  rw [«exact_sum/2»]
  have p1 : e1 - min e1 e2 = (((e1 - min e1 e2).toNat : Nat) : Int) := by omega
  have p2 : e2 - min e1 e2 = (((e2 - min e1 e2).toNat : Nat) : Int) := by omega
  simp only [min_int, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
  rw [p1, p2, test_pow10, test_pow10]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»]
  unfold exactXP
  generalize s1 * c1 * 10 ^ (e1 - min e1 e2).toNat + s2 * c2 * 10 ^ (e2 - min e1 e2).toNat = v
  split
  · rename_i heq; simp at heq; subst heq; simp
  · rename_i hne
    have v0 : v ≠ 0 := fun h => hne (by rw [h])
    simp only [v0, ite_false, Lynx.Except.guard_ok, cmp_lt, sgn]
    by_cases n : v < 0
    · simp [n]; omega
    · simp [n]; omega

theorem add_precision (x y p mode : Term) (requires : «add_precision:requires/4» x y p mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_precision:ensures/4» Erlang.program.fun_table depth x y p mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_precision:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨⟨fx, fy⟩, hint⟩, hpos⟩, hmode⟩, hz⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  obtain ⟨P, hP, rfl⟩ := int_pos_nat hint hpos
  obtain ⟨m, rfl⟩ := mode_spec (by simpa using hmode)
  have hX : exactXP s1 c1 e1 s2 c2 e2 ≠ 0 := by
    intro h0
    simp only [exact_sum_tupleP, h0, ite_true, Lynx.Except.ok_bind] at hz
    simp [ne_atoms, boolT] at hz
  simp only [exact_sum_tupleP, hX, ite_false, Lynx.Except.ok_bind, rounded_to_spec] at hn
  have hn' := normal_at_spec _ _ _ hn
  obtain ⟨r0, rb, req⟩ := addMP_round P m hP s1 c1 e1 s2 c2 e2 hs1 hs2 hX
  rw [← req] at hn'
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «add_precision:ensures/4», pure_bind]
  apply with_seq (P := P) (m := m)
    (v := decA (rndL P m (sgn (exactXP s1 c1 e1 s2 c2 e2)) (exactXP s1 c1 e1 s2 c2 e2).natAbs (min e1 e2)))
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.PrecisionLawsTest:-add_precision:ensures/4-fun-0-/0».call,
      «-add_precision:ensures/4-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    refine add_reach _ _ (ofTable_inner Erlang.program.fun_table n)
      (E := _) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) s1 c1 e1 s2 c2 e2 _ (fun env' => ?_) env henv
    rw [← req]
    exact ctx4_any (G := []) _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP _ _ _ _ r0 rb hn'.1 hn'.2 env'
  · intro env
    refine ⟨env, ?_⟩
    simp only [exact_sum_tupleP, hX, ite_false, rounded_to_spec, decimal_tuple, ofExcept_ok_bind, rok_bind,
      Erlang.erlang.«==/2_self», Result.ofExcept_ok]
    exact Reach.ok _ _

end DecimalLaws
