module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SignalsLawsTest
public import Erlang.program
public import DecimalLaws.SigAddRound
public import DecimalLaws.SigMult

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The default context, from a fresh process, records in its flags what rounding
the exact sum of two finite decimals drops (`add_flags`). Every path of
`addMP` passes the context an operand that the exact sum is, followed by some
digits it stands for with its sticky bit (`FlagsTo`), so rounding the operand
drops a nonzero digit exactly when rounding the exact sum does (`flagsC_tail`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SignalsLawsTest Elixir.DecimalLaws

/-- The operand and sticky bit `r` round to the exact sum `X` at exponent `e`,
which is the operand followed by some digits `t` the sticky bit stands for. -/
def FlagsTo (P : Nat) (m : Mode) (r : Int × Nat × Int × Bool) (X e : Int) : Prop :=
  RoundsToP P m r X e ∧
    ∃ k t : Nat, t < 10 ^ k ∧ X.natAbs = r.2.1 * 10 ^ k + t ∧ e = r.2.2.1 - k ∧
      r.2.2.2 = decide (t ≠ 0) ∧ ((k ≠ 0 ∨ t ≠ 0) → P < ndig r.2.1)

theorem flagsTo_exact (P : Nat) (m : Mode) (hP : 1 ≤ P) (r : Int × Nat × Int × Bool) (X e : Int) (hX : X ≠ 0)
    (h1 : r.1 = sgn X) (h2 : r.2.1 = X.natAbs) (h3 : r.2.2.1 = e) (h4 : r.2.2.2 = false) :
    FlagsTo P m r X e := by
  refine ⟨roundsTo_exactP P m hP r X e hX h1 h2 h3 h4, 0, 0, by simp, by simp [h2], by simp [h3],
    by simp [h4], by simp⟩

theorem flagsTo_tail (P : Nat) (m : Mode) (hP : 1 ≤ P) (r : Int × Nat × Int × Bool) (X e : Int)
    (h1 : r.1 = sgn X) (k t : Nat) (ht : t < 10 ^ k) (hA : X.natAbs = r.2.1 * 10 ^ k + t) (he : e = r.2.2.1 - k)
    (hs : r.2.2.2 = decide (t ≠ 0)) (hn : P < ndig r.2.1) : FlagsTo P m r X e :=
  ⟨roundsTo_tailP P m hP r X e h1 k t ht hA he hs hn, k, t, ht, hA, he, hs, fun _ => hn⟩

theorem zero_flags (P : Nat) (m : Mode) (hP : 1 ≤ P) (ze s : Int) (c : Nat) (e : Int) (hs : s = 1 ∨ s = -1)
    (c0 : c ≠ 0) :
    FlagsTo P m ((zeroP P ze s c e).1, (zeroP P ze s c e).2.1, (zeroP P ze s c e).2.2, false)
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
    apply flagsTo_exact P m hP _ _ _ nz sg.symm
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
      apply flagsTo_tail P m hP _ _ _ sg.symm j 0 (pow10_posA j)
      · simp only [ab, sc, Nat.add_zero, ← Nat.pow_add, Nat.mul_assoc]
        congr 2; omega
      · simp only; omega
      · simp
      · simp only [sc, ndig_mul c k (by omega)]; unfold adjP at hk; omega
    · simp only [z1, z2, ite_false]
      apply flagsTo_exact P m hP _ _ _ nz sg.symm
      · rw [ab]; show c * 10 ^ (e - ze).toNat = _; congr 2; omega
      · show ze = min ze e; omega
      · rfl

theorem addMP_flags (P : Nat) (m : Mode) (hP : 1 ≤ P) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hX : exactXP s1 c1 e1 s2 c2 e2 ≠ 0) :
    FlagsTo P m (addMP P m s1 c1 e1 s2 c2 e2) (exactXP s1 c1 e1 s2 c2 e2) (min e1 e2) := by
  unfold addMP
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2; exfalso; apply hX; simp [exactXP]
  · subst z1
    rw [ite_f (by simp [z2]), ite_t rfl]
    have hx : exactXP s1 0 e1 s2 c2 e2 = s2 * c2 * 10 ^ (e2 - min e1 e2).toNat := by simp [exactXP]
    rw [hx]
    exact zero_flags P m hP e1 s2 c2 e2 hs2 z2
  · subst z2
    rw [ite_f (by simp [z1]), ite_f z1, ite_t rfl]
    have hx : exactXP s1 c1 e1 s2 0 e2 = s1 * c1 * 10 ^ (e1 - min e2 e1).toNat := by
      simp [exactXP, Int.min_comm]
    rw [hx, Int.min_comm e1 e2]
    exact zero_flags P m hP e2 s1 c1 e1 hs1 z1
  · rw [ite_f (by simp [z1]), ite_f z1, ite_f z2]
    by_cases ee : e1 = e2
    · subst ee
      rw [ite_t rfl]
      have hx : exactXP s1 c1 e1 s2 c2 e1 = s1 * c1 + s2 * c2 := by simp [exactXP]
      rw [hx] at hX ⊢
      exact flagsTo_exact P m hP _ _ _ hX (addSignP_nonzero _ _ _ _ hX) rfl (by simp) rfl
    · rw [ite_f ee]
      by_cases gap : (P : Int) + 2 < ((adjP c1 e1 - adjP c2 e2).natAbs : Int)
      · rw [ite_t gap]
        by_cases o : adjP c2 e2 ≤ adjP c1 e1
        · rw [ite_t o]
          obtain ⟨-, h1, hn, k, t, ht, hA, he, hst⟩ :=
            bounded_roundP P m s1 c1 e1 s2 c2 e2 s1 s2 hs1 hs2 z1 z2 (by omega)
          exact flagsTo_tail P m hP _ _ _ h1 k t ht hA he hst (by omega)
        · rw [ite_f o]
          obtain ⟨-, h1, hn, k, t, ht, hA, he, hst⟩ :=
            bounded_roundP P m s2 c2 e2 s1 c1 e1 s1 s2 hs2 hs1 z2 z1 (by omega)
          have hY : s2 * c2 * 10 ^ (e2 - min e2 e1).toNat + s1 * c1 * 10 ^ (e1 - min e2 e1).toNat =
              exactXP s1 c1 e1 s2 c2 e2 := by
            unfold exactXP; rw [Int.min_comm]; omega
          rw [hY] at h1 hA
          rw [Int.min_comm] at he
          exact flagsTo_tail P m hP _ _ _ h1 k t ht hA he hst (by omega)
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
        exact flagsTo_exact P m hP _ _ _ hX (addSignP_nonzero _ _ _ _ hX) rfl rfl rfl

theorem exact_sum_tupleS (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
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


theorem add_flags (x y : Term) (requires : «add_flags:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_flags:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_flags:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨fx, fy⟩, hz⟩, hadj⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  have hX : exactXP s1 c1 e1 s2 c2 e2 ≠ 0 := by
    intro h0
    simp only [exact_sum_tupleS, h0, ite_true, Lynx.Except.ok_bind] at hz
    simp [ne_atoms, boolT] at hz
  simp only [exact_sum_tupleS, hX, ite_false, Lynx.Except.ok_bind, adjusted_spec, cmp_ge] at hadj
  have hadj' : -6143 ≤ min e1 e2 + ndig (exactXP s1 c1 e1 s2 c2 e2).natAbs - 1 := by
    by_cases q : -6143 ≤ min e1 e2 + ndig (exactXP s1 c1 e1 s2 c2 e2).natAbs - 1
    · exact q
    · simp [q, boolT] at hadj
  simp only [exact_sum_tupleS, hX, ite_false, Lynx.Except.ok_bind, rounded_specS] at hn
  obtain ⟨s, c, e, hc, he, heq⟩ := normal_specS hn
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at heq
  obtain ⟨-, hcq, heq⟩ := heq
  obtain ⟨⟨r0, rb, req⟩, k, t, ht, hA, hek, hst, hbig⟩ := addMP_flags 34 .half_up (by omega) s1 c1 e1 s2 c2 e2
    hs1 hs2 hX
  generalize hr : addMP 34 .half_up s1 c1 e1 s2 c2 e2 = r at r0 rb req hA hek hst hbig
  have r1 : 1 ≤ r.2.1 := by omega
  have nX := ndig_tailA r.2.1 k t r1 ht
  have hadjr : -6143 ≤ r.2.2.1 + ndig r.2.1 - 1 := by rw [← hA] at nX; omega
  have n2 : (rndCtx 34 .half_up r.1 r.2.1 r.2.2.1 r.2.2.2).2.2 +
      ndig (rndCtx 34 .half_up r.1 r.2.1 r.2.2.1 r.2.2.2).2.1 - 1 ≤ 6144 := by
    rw [req]
    have h1 : (rndL 34 .half_up (sgn (exactXP s1 c1 e1 s2 c2 e2)) (exactXP s1 c1 e1 s2 c2 e2).natAbs
      (min e1 e2)).2.1 = c := by exact_mod_cast hcq
    rw [h1, heq]
    have := ndig_le_of_lt c 34 (by omega) hc
    omega
  have hfl : flagsC r.2.1 r.2.2.2 = flagsC (exactXP s1 c1 e1 s2 c2 e2).natAbs false := by
    rw [hst, hA]
    exact flagsC_tail r.2.1 k t r1 ht hbig
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «add_flags:ensures/2», pure_bind]
  have hbody : ∃ v env1 E1, Reach {} ((Dispatcher.ofTable Erlang.program.fun_table (n + 2)).call
      (.function false "Elixir.Decimal.SignalsLawsTest" "-add_flags:ensures/2-fun-0-" 0
        #[.tuple #[.integer s1, .integer c1, .integer e1], .tuple #[.integer s2, .integer c2, .integer e2]]) #[])
      v env1 ∧ ctxVal env1 = .map E1 ∧
        CtxOk E1 34 .half_up (atoms (flagsC (exactXP s1 c1 e1 s2 c2 e2).natAbs false)) := by
    simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-add_flags:ensures/2-fun-0-/0».call,
      «-add_flags:ensures/2-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    obtain ⟨v, env1, E1, h1, he1, hE1⟩ := ctx4_flags (Dispatcher.ofTable Erlang.program.fun_table n) defE_ok
      r.1 r.2.1 r.2.2.1 r.2.2.2 r0 rb hadjr n2 {} ctxVal_empty
    rw [hfl] at hE1
    obtain ⟨env2, h2, hq⟩ := add_reach (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
      (Dispatcher.ofTable Erlang.program.fun_table n) (ofTable_inner _ n) defE_ok s1 c1 e1 s2 c2 e2 v {}
      ctxVal_empty (fun env => ctxVal env = .map E1) ⟨env1, by rw [hr]; exact h1, he1⟩
    exact ⟨v, env2, E1, h2, hq, hE1⟩
  obtain ⟨env', hf⟩ := flags_after_reach _ _ {} _ hbody (sort_flags _ _)
  refine seq_reach (env' := env') (Reach.bind hf ?_)
  simp only [exact_sum_tupleS, hX, ite_false, expected_spec, Result.ofExcept_ok, rok_bind,
    Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

end DecimalLaws
