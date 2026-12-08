module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.AddLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Add

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

namespace DecimalLaws
open Elixir.Decimal.AddLawsTest Elixir.DecimalLaws

theorem finite_spec (x : Term) (h : «finite?/1» x = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ x = .tuple #[.integer s, .integer c, .integer e] := by
  unfold «finite?/1» at h
  split at h
  · rename_i a b c
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hb0⟩, hc⟩ := h
    cases b <;> simp [Erlang.erlang.«is_integer/1»] at hb
    cases c <;> simp [Erlang.erlang.«is_integer/1»] at hc
    rename_i n m
    simp only [Erlang.erlang.«>=/2_integers»] at hb0
    have n0 : 0 ≤ n := by by_cases h : 0 ≤ n <;> simp [h] at hb0; exact h
    cases a <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
      Term.Compare.compareStep] at ha
    rename_i a
    refine ⟨a, n.toNat, m, by omega, ?_⟩
    simp [Int.toNat_of_nonneg n0]
  · simp at h

theorem decimal_tuple (s c e : Int) :
    «decimal/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (dec s c e) := id rfl

theorem good_empty : GoodEnv {} := by
  refine ⟨[], ?_⟩
  simp only [ctxVal, lookupCtx, atoms_nil]
  rfl

theorem add_commutative (x y : Term) (requires : «add_commutative:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_commutative:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_commutative:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨s1, c1, e1, -, rfl⟩ := finite_spec x requires.1
  obtain ⟨s2, c2, e2, -, rfl⟩ := finite_spec y requires.2
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD : (Dispatcher.ofTable Erlang.program.fun_table (n + 1)).inner =
      some (Dispatcher.ofTable Erlang.program.fun_table n) := rfl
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

/-- The sign of a nonzero sum. -/
def sgn (v : Int) : Int := if v < 0 then -1 else 1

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

theorem of_ite_true {p : Prop} [Decidable p]
    (h : Except.ok (if p then Term.true else Term.false) = (Except.ok (Term.atom "true") : Except Exception Term)) :
    p := by
  by_cases hp : p
  · exact hp
  · simp [hp] at h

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
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec x fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec y fy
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
  have hD : (Dispatcher.ofTable Erlang.program.fun_table (n + 1)).inner =
      some (Dispatcher.ofTable Erlang.program.fun_table n) := rfl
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

end DecimalLaws
