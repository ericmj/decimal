module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.AddLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Add
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.Negate
public import DecimalLaws.AddRounded

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

namespace DecimalLaws
open Elixir.Decimal.AddLawsTest Elixir.DecimalLaws

theorem add_commutative (x y : Term) (requires : «add_commutative:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_commutative:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_commutative:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨s1, c1, e1, -, rfl⟩ := finite_spec requires.1
  obtain ⟨s2, c2, e2, -, rfl⟩ := finite_spec requires.2
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  obtain ⟨v, -, hv⟩ := ctx4_writes (Dispatcher.ofTable Erlang.program.fun_table n)
    (addM s1 c1 e1 s2 c2 e2).1 (addM s1 c1 e1 s2 c2 e2).2.1 (addM s1 c1 e1 s2 c2 e2).2.2.1
    (addM s1 c1 e1 s2 c2 e2).2.2.2
  have w1 := add_writes _ _ hD s1 c1 e1 s2 c2 e2 v hv
  have w2 := add_writes _ _ hD s2 c2 e2 s1 c1 e1 v (by rw [← addM_comm]; exact hv)
  simp only [Lynx.apply_eq, «add_commutative:ensures/2», decimal_tuple, ofExcept_ok_bind]
  obtain ⟨env1, g1, r1⟩ := w1 {} good_empty (fun a =>
    Elixir.Decimal.«add/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s2 c2 e2) (dec s1 c1 e1) >>=
      fun b => Result.ofExcept (Erlang.erlang.«==/2» a b))
  obtain ⟨env2, g2, r2⟩ := w2 env1 g1 (fun b => Result.ofExcept (Erlang.erlang.«==/2» v b))
  unfold Lynx.sequential
  rw [r1]
  rw [r2]
  simp

theorem sum_tuple (s1 c1 s2 c2 e : Int) (h : s1 * c1 + s2 * c2 ≠ 0) :
    «sum/2» (.tuple #[.integer s1, .integer c1, .integer e]) (.tuple #[.integer s2, .integer c2, .integer e]) =
      .ok (.tuple #[.integer (sgn (s1 * c1 + s2 * c2)), .integer (s1 * c1 + s2 * c2).natAbs, .integer e]) := by
  simp only [«sum/2», Lynx.Except.guard_ok, Erlang.erlang.«=:=/2_self», Term.true,
    Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind]
  generalize s1 * c1 + s2 * c2 = v at h ⊢
  split
  · rename_i heq; simp at heq; omega
  · simp only [Lynx.Except.guard_ok, cmp_lt, sgn]
    by_cases n : v < 0
    · simp [n, Erlang.erlang.«-/1_integer»]; omega
    · simp [n]; omega

theorem sum_zero (s1 c1 s2 c2 e : Int) (h : s1 * c1 + s2 * c2 = 0) :
    «sum/2» (.tuple #[.integer s1, .integer c1, .integer e]) (.tuple #[.integer s2, .integer c2, .integer e]) =
      .ok (.atom "zero") := by
  simp only [«sum/2», Lynx.Except.guard_ok, Erlang.erlang.«=:=/2_self», Term.true,
    Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind, h]
  rfl

theorem add_exact (x y : Term) (requires : «add_exact:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_exact:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_exact:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨fx, fy⟩, he⟩, hz⟩, hr⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  simp [Erlang.erlang.«element/2»] at he
  subst he
  have hv : s1 * (c1 : Int) + s2 * c2 ≠ 0 := by
    intro h0
    rw [sum_zero _ _ _ _ _ h0] at hz
    simp [ne_atoms, boolT] at hz
  rw [sum_tuple _ _ _ _ _ hv, Lynx.Except.ok_bind] at hr
  have b := representable_nat hr
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have w := add_exact_writes _ _ (ofTable_inner Erlang.program.fun_table n) s1 c1 s2 c2 e1 hs1 hs2 hv b.1
    b.2.1 b.2.2
  apply seq_writes
  simp only [Lynx.apply_eq, «add_exact:ensures/2», decimal_tuple, ofExcept_ok_bind, sum_tuple _ _ _ _ _ hv]
  apply writes_bind w
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

theorem exact_sum_tuple (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    «exact_sum/2» (.tuple #[.integer s1, .integer c1, .integer e1]) (.tuple #[.integer s2, .integer c2, .integer e2]) =
      if exactX s1 c1 e1 s2 c2 e2 = 0 then .ok (.atom "zero")
      else .ok (.tuple #[.integer (sgn (exactX s1 c1 e1 s2 c2 e2)), .integer (exactX s1 c1 e1 s2 c2 e2).natAbs,
        .integer (min e1 e2)]) := by
  rw [«exact_sum/2»]
  have p1 : e1 - min e1 e2 = (((e1 - min e1 e2).toNat : Nat) : Int) := by omega
  have p2 : e2 - min e1 e2 = (((e2 - min e1 e2).toNat : Nat) : Int) := by omega
  simp only [min_int, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
  rw [p1, p2, test_pow10, test_pow10]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»]
  unfold exactX
  generalize s1 * c1 * 10 ^ (e1 - min e1 e2).toNat + s2 * c2 * 10 ^ (e2 - min e1 e2).toNat = v
  split
  · rename_i heq; simp at heq; subst heq; simp
  · rename_i hne
    have v0 : v ≠ 0 := fun h => hne (by rw [h])
    simp only [v0, ite_false, Lynx.Except.guard_ok, cmp_lt, sgn]
    by_cases n : v < 0
    · simp [n]; omega
    · simp [n]; omega

theorem add_rounded (x y : Term) (requires : «add_rounded:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_rounded:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_rounded:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨fx, fy⟩, hz⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  have hX : exactX s1 c1 e1 s2 c2 e2 ≠ 0 := by
    intro h0
    simp only [exact_sum_tuple, h0, ite_true, Lynx.Except.ok_bind] at hz
    simp [ne_atoms, boolT] at hz
  simp only [exact_sum_tuple, hX, ite_false, Lynx.Except.ok_bind, rounded_spec] at hn
  obtain ⟨s, c, e, -, -, r2, r3, -, he⟩ := normal_spec hn
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at he
  obtain ⟨-, -, rfl⟩ := he
  obtain ⟨nz, h35, heq⟩ := addM_round s1 c1 e1 s2 c2 e2 hs1 hs2 hX
  rw [← heq] at r2 r3
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have w := add_writes _ _ (ofTable_inner Erlang.program.fun_table n) s1 c1 e1 s2 c2 e2 _ (fun G =>
    ctx4_rounded (Dispatcher.ofTable Erlang.program.fun_table n) _ _ _ _ nz h35 r2 r3 G)
  rw [heq] at w
  apply seq_writes
  simp only [Lynx.apply_eq, «add_rounded:ensures/2», decimal_tuple, ofExcept_ok_bind, exact_sum_tuple, hX,
    ite_false, rounded_spec]
  apply writes_bind w
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

theorem sub_code (n : Nat) (s1 c1 e1 s2 c2 e2 : Int) :
    Elixir.Decimal.«sub/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2) =
      Elixir.Decimal.«add/2» (Dispatcher.ofTable Erlang.program.fun_table n) (dec s1 c1 e1) (dec (-s2) c2 e2) := by
  rw [ofTable_succ, Elixir.Decimal.«sub/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«-/1_integer», Result.ofExcept_ok, rok_bind, is_map_dec, Result.guard_eq,
    Result.tryWith_ok, update_sign_dec, Term.true]

theorem negated_tuple (s c e : Int) :
    «negated/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (.tuple #[.integer (-s), .integer c, .integer e]) :=
  by simp [«negated/1»]

theorem sub_add (x y : Term) (requires : «sub_add:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sub_add:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«sub_add:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨s1, c1, e1, -, rfl⟩ := finite_spec requires.1
  obtain ⟨s2, c2, e2, -, rfl⟩ := finite_spec requires.2
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 + 1 := ⟨depth - 2, by omega⟩
  obtain ⟨v, hv⟩ := ctx4_writes_all (addM s1 c1 e1 (-s2) c2 e2).1 (addM s1 c1 e1 (-s2) c2 e2).2.1
    (addM s1 c1 e1 (-s2) c2 e2).2.2.1 (addM s1 c1 e1 (-s2) c2 e2).2.2.2
  have w1 := add_writes _ _ (ofTable_inner Erlang.program.fun_table n) s1 c1 e1 (-s2) c2 e2 v (hv _)
  have w2 := add_writes _ _ (ofTable_inner Erlang.program.fun_table (n + 1)) s1 c1 e1 (-s2) c2 e2 v (hv _)
  apply seq_writes
  simp only [Lynx.apply_eq, «sub_add:ensures/2», decimal_tuple, ofExcept_ok_bind, sub_code, negated_tuple]
  apply writes_bind w1
  apply writes_bind w2
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

theorem sub_self (x : Term) (requires : «sub_self:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sub_self:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«sub_self:requires/1»] at requires
  obtain ⟨s, c, e, hs, -, r2, r3, rfl⟩ := representable_spec requires
  have am : addM s c e (-s) c e = (1, 0, e, false) := by
    have sg : addSignM s (-s) 0 = 1 := by unfold addSignM; rcases hs with rfl | rfl <;> simp
    unfold addM
    by_cases z : c = 0
    · subst z; simp [sg]
    · simp only [z, and_self, ite_false, ite_true, false_and]
      rw [show s * (c : Int) + -s * c = 0 by rw [Int.neg_mul]; omega, sg]
      rfl
  have n0 : ndig 0 = 1 := by rw [ndig]; simp
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 + 1 := ⟨depth - 2, by omega⟩
  have w := add_writes _ _ (ofTable_inner Erlang.program.fun_table n) s c e (-s) c e (dec 1 0 e) (fun G => by
    rw [am]
    simp only [Elixir.Decimal.«context/4», ctx_keys_struct]
    exact ctx5_writes _ 1 0 e [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩) (by omega) r2
      (by simp only [n0]; omega) G)
  have el : Erlang.erlang.«element/2» (.integer 3) (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.integer e) := by simp [Erlang.erlang.«element/2»]
  apply seq_writes
  simp only [Lynx.apply_eq, «sub_self:ensures/1», decimal_tuple, ofExcept_ok_bind, sub_code, el]
  apply writes_bind w
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

theorem add_associative (x y z : Term) (requires : «add_associative:requires/3» x y z = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_associative:ensures/3» Erlang.program.fun_table depth x y z) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_associative:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fx, fy⟩, fz⟩, hxy⟩, hyz⟩, z12⟩, z23⟩, r12⟩, r23⟩, r123⟩ := requires
  obtain ⟨s1, c1, e, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  obtain ⟨s3, c3, e3, hs3, rfl⟩ := finite_spec fz
  simp [Erlang.erlang.«element/2»] at hxy hyz
  subst hxy hyz
  have v12 : s1 * (c1 : Int) + s2 * c2 ≠ 0 := by
    intro h0
    rw [sum_zero _ _ _ _ _ h0] at z12
    simp [ne_atoms, boolT] at z12
  have v23 : s2 * (c2 : Int) + s3 * c3 ≠ 0 := by
    intro h0
    rw [sum_zero _ _ _ _ _ h0] at z23
    simp [ne_atoms, boolT] at z23
  rw [sum_tuple _ _ _ _ _ v12, Lynx.Except.ok_bind] at r12 r123
  rw [sum_tuple _ _ _ _ _ v23, Lynx.Except.ok_bind] at r23
  have v123 : sgn (s1 * c1 + s2 * c2) * ((s1 * (c1 : Int) + s2 * c2).natAbs : Int) + s3 * c3 ≠ 0 := by
    intro h0
    rw [sum_zero _ _ _ _ _ h0, Lynx.Except.ok_bind] at r123
    obtain ⟨_, _, _, -, -, -, -, h⟩ := representable_spec r123
    cases h
  rw [sum_tuple _ _ _ _ _ v123, Lynx.Except.ok_bind] at r123
  have b12 := representable_nat r12
  have b23 := representable_nat r23
  have b123 := representable_nat r123
  rw [sgn_mul_natAbs] at b123
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  have L1 := add_exact_writes _ _ hD s1 c1 s2 c2 e hs1 hs2 v12 b12.1 b12.2.1 b12.2.2
  have L2 := add_exact_writes _ _ hD (sgn (s1 * c1 + s2 * c2)) (s1 * (c1 : Int) + s2 * c2).natAbs s3 c3 e
    (sgn_cases _) hs3 v123 (by rw [sgn_mul_natAbs]; exact b123.1) b12.2.1 b12.2.2
  have R1 := add_exact_writes _ _ hD s2 c2 s3 c3 e hs2 hs3 v23 b23.1 b23.2.1 b23.2.2
  have v123' : s1 * (c1 : Int) + sgn (s2 * c2 + s3 * c3) * ((s2 * (c2 : Int) + s3 * c3).natAbs : Int) ≠ 0 := by
    rw [sgn_mul_natAbs, ← Int.add_assoc]
    rw [sgn_mul_natAbs] at v123
    exact v123
  have R2 := add_exact_writes _ _ hD s1 c1 (sgn (s2 * c2 + s3 * c3)) (s2 * (c2 : Int) + s3 * c3).natAbs e
    hs1 (sgn_cases _) v123' (by rw [sgn_mul_natAbs, ← Int.add_assoc]; exact b123.1) b12.2.1 b12.2.2
  apply seq_writes
  simp only [Lynx.apply_eq, «add_associative:ensures/3», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind L1
  apply writes_bind L2
  apply writes_bind R1
  apply writes_bind R2
  rw [sgn_mul_natAbs, sgn_mul_natAbs, Int.add_assoc]
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

theorem sgn_neg (v : Int) (h : v ≠ 0) : sgn (-v) = -sgn v := by
  unfold sgn; split <;> split <;> omega

theorem exactX_neg (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    exactX (-s1) c1 e1 (-s2) c2 e2 = -exactX s1 c1 e1 s2 c2 e2 := by
  unfold exactX
  simp only [Int.neg_mul, Int.neg_add]

theorem exactX_swap_neg (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    exactX s2 c2 e2 (-s1) c1 e1 = -exactX s1 c1 e1 (-s2) c2 e2 := by
  unfold exactX
  rw [Int.min_comm e2 e1]
  simp only [Int.neg_mul, Int.neg_add, Int.neg_neg]
  rw [Int.add_comm]

/-- `add/2` of two finite decimals whose exact sum is nonzero returns `rounded/1` of
that sum when its exponent is representable. -/
theorem add_round_writes (n : Nat) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hX : exactX s1 c1 e1 s2 c2 e2 ≠ 0)
    (lo : -6176 ≤ (rnd (sgn (exactX s1 c1 e1 s2 c2 e2)) (exactX s1 c1 e1 s2 c2 e2).natAbs (min e1 e2)).2.2)
    (hi : (rnd (sgn (exactX s1 c1 e1 s2 c2 e2)) (exactX s1 c1 e1 s2 c2 e2).natAbs (min e1 e2)).2.2 ≤ 6111) :
    Writes (Elixir.Decimal.«add/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1)
      (dec s2 c2 e2)) (decR (rnd (sgn (exactX s1 c1 e1 s2 c2 e2)) (exactX s1 c1 e1 s2 c2 e2).natAbs (min e1 e2))) := by
  obtain ⟨nz, h35, heq⟩ := addM_round s1 c1 e1 s2 c2 e2 hs1 hs2 hX
  rw [← heq] at lo hi
  have w := add_writes _ _ (ofTable_inner Erlang.program.fun_table n) s1 c1 e1 s2 c2 e2 _ (fun G =>
    ctx4_rounded (Dispatcher.ofTable Erlang.program.fun_table n) _ _ _ _ nz h35 lo hi G)
  rw [heq] at w
  exact w

theorem add_negate (x y : Term) (requires : «add_negate:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_negate:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_negate:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨fx, fy⟩, hz⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  have hX : exactX s1 c1 e1 s2 c2 e2 ≠ 0 := by
    intro h0
    simp only [exact_sum_tuple, h0, ite_true, Lynx.Except.ok_bind] at hz
    simp [ne_atoms, boolT] at hz
  simp only [exact_sum_tuple, hX, ite_false, Lynx.Except.ok_bind, rounded_spec] at hn
  obtain ⟨s, c, e, -, r1, r2, r3, -, he⟩ := normal_spec hn
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true,
    Int.natCast_inj] at he
  obtain ⟨-, rfl, rfl⟩ := he
  have hX' : exactX (-s1) c1 e1 (-s2) c2 e2 ≠ 0 := by rw [exactX_neg]; omega
  have snd : (rnd (sgn (exactX (-s1) c1 e1 (-s2) c2 e2)) (exactX (-s1) c1 e1 (-s2) c2 e2).natAbs (min e1 e2)).2 =
      (rnd (sgn (exactX s1 c1 e1 s2 c2 e2)) (exactX s1 c1 e1 s2 c2 e2).natAbs (min e1 e2)).2 := by
    rw [exactX_neg, Int.natAbs_neg]
    exact rnd_snd _ _ _ _
  have fst : (rnd (sgn (exactX (-s1) c1 e1 (-s2) c2 e2)) (exactX (-s1) c1 e1 (-s2) c2 e2).natAbs (min e1 e2)).1 =
      -(rnd (sgn (exactX s1 c1 e1 s2 c2 e2)) (exactX s1 c1 e1 s2 c2 e2).natAbs (min e1 e2)).1 := by
    rw [rnd_fst, rnd_fst, exactX_neg, sgn_neg _ hX]
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have w1 := add_round_writes n (-s1) c1 e1 (-s2) c2 e2 (by omega) (by omega) hX' (by rw [snd]; exact r2)
    (by rw [snd]; exact r3)
  have w2 := add_round_writes n s1 c1 e1 s2 c2 e2 hs1 hs2 hX r2 r3
  have w3 := negate_writes n (rnd (sgn (exactX s1 c1 e1 s2 c2 e2)) (exactX s1 c1 e1 s2 c2 e2).natAbs (min e1 e2)).1
    _ _ (rnd_ne_zero _ _ _ (by omega)) r1 r2 r3
  apply seq_writes
  simp only [Lynx.apply_eq, «add_negate:ensures/2», negated_tuple, decimal_tuple, ofExcept_ok_bind]
  apply writes_bind w1
  apply writes_bind w2
  apply writes_bind w3
  show Writes (Result.ofExcept (Erlang.erlang.«==/2» (dec _ _ _) _)) _
  rw [fst, snd]
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

theorem sub_anticommutative (x y : Term) (requires : «sub_anticommutative:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sub_anticommutative:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«sub_anticommutative:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨fx, fy⟩, hz⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  simp only [negated_tuple, Lynx.Except.ok_bind] at hz hn
  have hX : exactX s1 c1 e1 (-s2) c2 e2 ≠ 0 := by
    intro h0
    simp only [exact_sum_tuple, h0, ite_true, Lynx.Except.ok_bind] at hz
    simp [ne_atoms, boolT] at hz
  simp only [exact_sum_tuple, hX, ite_false, Lynx.Except.ok_bind, rounded_spec] at hn
  obtain ⟨s, c, e, -, r1, r2, r3, -, he⟩ := normal_spec hn
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true,
    Int.natCast_inj] at he
  obtain ⟨-, rfl, rfl⟩ := he
  have hX' : exactX s2 c2 e2 (-s1) c1 e1 ≠ 0 := by rw [exactX_swap_neg]; omega
  have snd : (rnd (sgn (exactX s2 c2 e2 (-s1) c1 e1)) (exactX s2 c2 e2 (-s1) c1 e1).natAbs (min e2 e1)).2 =
      (rnd (sgn (exactX s1 c1 e1 (-s2) c2 e2)) (exactX s1 c1 e1 (-s2) c2 e2).natAbs (min e1 e2)).2 := by
    rw [exactX_swap_neg, Int.natAbs_neg, Int.min_comm e2 e1]
    exact rnd_snd _ _ _ _
  have fst : (rnd (sgn (exactX s2 c2 e2 (-s1) c1 e1)) (exactX s2 c2 e2 (-s1) c1 e1).natAbs (min e2 e1)).1 =
      -(rnd (sgn (exactX s1 c1 e1 (-s2) c2 e2)) (exactX s1 c1 e1 (-s2) c2 e2).natAbs (min e1 e2)).1 := by
    rw [rnd_fst, rnd_fst, exactX_swap_neg, sgn_neg _ hX]
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 + 1 := ⟨depth - 2, by omega⟩
  have w1 := add_round_writes n s2 c2 e2 (-s1) c1 e1 hs2 (by omega) hX' (by rw [snd]; exact r2)
    (by rw [snd]; exact r3)
  have w2 := add_round_writes n s1 c1 e1 (-s2) c2 e2 hs1 (by omega) hX r2 r3
  have w3 := negate_writes (n + 1)
    (rnd (sgn (exactX s1 c1 e1 (-s2) c2 e2)) (exactX s1 c1 e1 (-s2) c2 e2).natAbs (min e1 e2)).1 _ _
    (rnd_ne_zero _ _ _ (by omega)) r1 r2 r3
  apply seq_writes
  simp only [Lynx.apply_eq, «sub_anticommutative:ensures/2», decimal_tuple, ofExcept_ok_bind, sub_code]
  apply writes_bind w1
  apply writes_bind w2
  apply writes_bind w3
  show Writes (Result.ofExcept (Erlang.erlang.«==/2» (dec _ _ _) _)) _
  rw [fst, snd]
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

end DecimalLaws
