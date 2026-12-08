module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.AddLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Add
public import DecimalLaws.Finite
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

theorem addM_exact (s1 : Int) (c1 : Nat) (s2 : Int) (c2 : Nat) (e : Int) (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) (h : s1 * c1 + s2 * c2 ≠ 0) :
    addM s1 c1 e s2 c2 e = (sgn (s1 * c1 + s2 * c2), (s1 * c1 + s2 * c2).natAbs, e, false) := by
  unfold addM sgn
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2; simp at h
  · subst z1; simp [zeroM, z2]; rcases hs2 with rfl | rfl <;> simp <;> omega
  · subst z2; simp [zeroM, z1]; rcases hs1 with rfl | rfl <;> simp <;> omega
  · simp [z1, z2, addSignM]
    by_cases p : 0 < s1 * ↑c1 + s2 * ↑c2
    · simp [p]; omega
    · have n : s1 * ↑c1 + s2 * ↑c2 < 0 := by omega
      simp [p, n]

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
  rw [sum_tuple _ _ _ _ _ hv] at hz hr
  simp only [Lynx.Except.ok_bind, «representable?/1», Lynx.Except.andAlso_eq_true, Term.true] at hr
  obtain ⟨⟨⟨-, hlt⟩, hlo⟩, hhi⟩ := hr
  simp only [Erlang.erlang.«</2_integers», Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers»] at hlt hlo hhi
  have hlt' := of_ite_true hlt
  have hlo' := of_ite_true hlo
  have hhi' := of_ite_true hhi
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  have am := addM_exact s1 c1 s2 c2 e1 hs1 hs2 hv
  obtain ⟨w, hw, hwr⟩ := ctx4_writes (Dispatcher.ofTable Erlang.program.fun_table n)
    (sgn (s1 * c1 + s2 * c2)) (s1 * (c1 : Int) + s2 * c2).natAbs e1 false
  have wv : w = dec (sgn (s1 * c1 + s2 * c2)) (s1 * (c1 : Int) + s2 * c2).natAbs e1 :=
    hw rfl (by omega) (by simp only [Nat.reducePow]; omega) hlo' hhi'
  subst wv
  have w1 := add_writes _ _ hD s1 c1 e1 s2 c2 e1 _ (by rw [am]; exact hwr)
  simp only [Lynx.apply_eq, «add_exact:ensures/2», decimal_tuple, ofExcept_ok_bind,
    sum_tuple _ _ _ _ _ hv]
  obtain ⟨env1, g1, r1⟩ := w1 {} good_empty (fun a =>
    Result.ofExcept (Erlang.erlang.«==/2» a (dec (sgn (s1 * c1 + s2 * c2)) (s1 * (c1 : Int) + s2 * c2).natAbs e1)))
  unfold Lynx.sequential
  rw [r1]
  simp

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

theorem update_sign_dec (s c e s' : Int) :
    Erlang.maps.«update/3» (.atom "sign") (.integer s') (dec s c e) = .ok (dec s' c e) := by
  simp [Erlang.maps.«update/3», Term.mapPut, dec]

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

end DecimalLaws
