module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.MultLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Run

@[expose] public section

open Lynx

/-!
The laws of `Decimal.mult/2` on finite decimals. With a level of call depth,
`mult/2` builds the exact product and calls `context/1` on it (`mult_code`); both
orders of the operands build the same struct, and `context_run` gives the same
value from any `Good` dictionary, so the second call sees the flags the first
recorded and still returns the same value.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem mult_code (n : Nat) (s1 c1 e1 s2 c2 e2 : Int) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n)
        (dec (if s1 = s2 then 1 else -1) (c1 * c2) (e1 + e2)) := by
  have hd : Dispatcher.ofTable Erlang.program.fun_table (n + 1) =
      Dispatcher.step Erlang.program.fun_table (some (Dispatcher.ofTable Erlang.program.fun_table n)) := rfl
  rw [hd, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», Lynx.Result.ofExcept_ok, rbind_ok, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Lynx.Result.pure_eq_ok]
  by_cases h : s1 = s2 <;> simp only [h, ↓reduceIte, Lynx.Term.«true», Lynx.Term.«false», rbind_ok]

open Elixir.Decimal.MultLawsTest Elixir.DecimalLaws in
theorem finite_spec {x : Term} (h : «finite?/1» x = .ok Term.true) :
    ∃ s c e : Int, x = .tuple #[.integer s, .integer c, .integer e] ∧ (s = 1 ∨ s = -1) ∧ 0 ≤ c := by
  rw [«finite?/1».eq_def] at h
  split at h
  · rename_i s c e
    simp only [Term.«true», Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨hs, hc⟩, hc0⟩, he⟩ := h
    cases c <;> simp [Erlang.erlang.«is_integer/1»] at hc
    cases e <;> simp [Erlang.erlang.«is_integer/1»] at he
    rename_i c e
    simp only [Erlang.erlang.«>=/2_integers», Term.«true»] at hc0
    have hc0' : 0 ≤ c := by
      by_cases q : 0 ≤ c
      · exact q
      · simp [q] at hc0
    cases s <;> simp [Term.isMember, Term.equalExact_eq_decide] at hs
    rename_i s
    exact ⟨s, c, e, rfl, by omega, hc0'⟩
  · simp at h

open Elixir.Decimal.MultLawsTest Elixir.DecimalLaws in
theorem decimal_tuple (s c e : Int) :
    «decimal/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (dec s c e) := rfl

theorem good_fresh : Good {} := ⟨[], rfl⟩

open Elixir.Decimal.MultLawsTest Elixir.DecimalLaws in
theorem mult_commutative (x y : Term)
    (requires : «mult_commutative:requires/2» x y = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_commutative:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_commutative:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨hx, hy⟩ := requires
  obtain ⟨s1, c1, e1, rfl, -, hc1⟩ := finite_spec hx
  obtain ⟨s2, c2, e2, rfl, -, hc2⟩ := finite_spec hy
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have swap : dec (if s2 = s1 then 1 else -1) (c2 * c1) (e2 + e1) =
      dec (if s1 = s2 then 1 else -1) (c1 * c2) (e1 + e2) := by
    rw [Int.mul_comm c2, Int.add_comm e2]
    by_cases h : s1 = s2
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte]
  obtain ⟨v, -, hrun⟩ := context_run (if s1 = s2 then 1 else -1) (c1 * c2) (e1 + e2)
    (Int.mul_nonneg hc1 hc2)
  simp only [Lynx.apply_eq, «mult_commutative:ensures/2», decimal_tuple, Lynx.Result.ofExcept_ok, rbind_ok,
    mult_code, swap, Lynx.sequential]
  obtain ⟨env1, g1, h1⟩ := hrun (Dispatcher.ofTable Erlang.program.fun_table n) _ {} [] good_fresh
  rw [h1]
  obtain ⟨env2, g2, h2⟩ := hrun (Dispatcher.ofTable Erlang.program.fun_table n) _ env1 [] g1
  rw [h2]
  simp

open Elixir.Decimal.MultLawsTest Elixir.DecimalLaws in
theorem product_tuple (s1 c1 e1 s2 c2 e2 : Int) :
    «product/2» (.tuple #[.integer s1, .integer c1, .integer e1])
      (.tuple #[.integer s2, .integer c2, .integer e2]) =
        .ok (.tuple #[.integer (s1 * s2), .integer (c1 * c2), .integer (e1 + e2)]) := rfl

open Elixir.Decimal.MultLawsTest Elixir.DecimalLaws in
theorem representable_spec {s c e : Int}
    (h : «representable?/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok Term.true) :
    c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 := by
  simp only [«representable?/1», Term.«true», Lynx.Except.andAlso_eq_true,
    Erlang.erlang.«</2_integers», Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers»] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · by_cases q : c < 10000000000000000000000000000000000
    · simp only [Int.reducePow]; exact q
    · simp [q] at h1
  · by_cases q : -6176 ≤ e
    · exact q
    · simp [q] at h2
  · by_cases q : e ≤ 6111
    · exact q
    · simp [q] at h3

open Elixir.Decimal.MultLawsTest Elixir.DecimalLaws in
theorem mult_exact (x y : Term)
    (requires : «mult_exact:requires/2» x y = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_exact:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_exact:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨hx, hy⟩, hr⟩ := requires
  obtain ⟨s1, c1, e1, rfl, hs1, hc1⟩ := finite_spec hx
  obtain ⟨s2, c2, e2, rfl, hs2, hc2⟩ := finite_spec hy
  rw [product_tuple, Lynx.Except.ok_bind] at hr
  obtain ⟨r1, r2, r3⟩ := representable_spec hr
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have sign : s1 * s2 = if s1 = s2 then 1 else -1 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  obtain ⟨v, hv, hrun⟩ := context_run (if s1 = s2 then 1 else -1) (c1 * c2) (e1 + e2)
    (Int.mul_nonneg hc1 hc2)
  rw [hv r1 r2 r3] at hrun
  simp only [Lynx.apply_eq, «mult_exact:ensures/2», decimal_tuple, Lynx.Result.ofExcept_ok, rbind_ok,
    mult_code, product_tuple, sign, Lynx.sequential]
  obtain ⟨env1, g1, h1⟩ := hrun (Dispatcher.ofTable Erlang.program.fun_table n) _ {} [] good_fresh
  rw [h1]
  simp

end DecimalLaws
