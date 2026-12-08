module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.MultLawsTest
public import Erlang.program
public import DecimalLaws.Context1
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.Rounded

@[expose] public section

open Lynx

/-!
The laws of `Decimal.mult/2` on finite decimals. With a level of call depth,
`mult/2` builds the exact product and calls `context/1` on it (`mult_code`); both
orders of the operands build the same struct, and `context1_writes` gives the
same value from any good dictionary, so the second call sees the flags the first
recorded and still returns the same value.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem mult_code (n : Nat) (s1 e1 s2 e2 : Int) (c1 c2 : Nat) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n)
        (dec (if s1 = s2 then 1 else -1) (c1 * c2 : Nat) (e1 + e2)) := by
  rw [ofTable_succ, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Result.pure_eq_ok, Int.natCast_mul]
  by_cases h : s1 = s2 <;> simp only [h, ↓reduceIte, Term.«true», Term.«false», rok_bind]

open Elixir.Decimal.MultLawsTest in
theorem mult_commutative (x y : Term)
    (requires : «mult_commutative:requires/2» x y = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_commutative:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_commutative:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨s1, c1, e1, -, rfl⟩ := finite_spec requires.1
  obtain ⟨s2, c2, e2, -, rfl⟩ := finite_spec requires.2
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have swap : dec (if s2 = s1 then 1 else -1) (c2 * c1 : Nat) (e2 + e1) =
      dec (if s1 = s2 then 1 else -1) (c1 * c2 : Nat) (e1 + e2) := by
    rw [Nat.mul_comm c2, Int.add_comm e2]
    by_cases h : s1 = s2
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte]
  obtain ⟨v, -, hv⟩ := context1_writes (Dispatcher.ofTable Erlang.program.fun_table n)
    (if s1 = s2 then 1 else -1) (c1 * c2) (e1 + e2)
  apply seq_writes
  simp only [Lynx.apply_eq, «mult_commutative:ensures/2», decimal_tuple, ofExcept_ok_bind, mult_code, swap]
  apply writes_bind hv
  apply writes_bind hv
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

open Elixir.Decimal.MultLawsTest in
theorem product_tuple (s1 c1 e1 s2 c2 e2 : Int) :
    «product/2» (.tuple #[.integer s1, .integer c1, .integer e1])
      (.tuple #[.integer s2, .integer c2, .integer e2]) =
        .ok (.tuple #[.integer (s1 * s2), .integer (c1 * c2), .integer (e1 + e2)]) := rfl

open Elixir.Decimal.MultLawsTest in
theorem mult_exact (x y : Term)
    (requires : «mult_exact:requires/2» x y = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_exact:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_exact:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨hx, hy⟩, hr⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec hx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec hy
  rw [product_tuple, Lynx.Except.ok_bind] at hr
  obtain ⟨s, c, e, -, r1, r2, r3, he⟩ := representable_spec hr
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at he
  obtain ⟨rfl, hc, rfl⟩ := he
  have hc : c1 * c2 = c := by exact_mod_cast hc
  subst hc
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have sign : s1 * s2 = if s1 = s2 then 1 else -1 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  obtain ⟨v, hv, hw⟩ := context1_writes (Dispatcher.ofTable Erlang.program.fun_table n)
    (if s1 = s2 then 1 else -1) (c1 * c2) (e1 + e2)
  rw [hv r1 r2 r3] at hw
  apply seq_writes
  simp only [Lynx.apply_eq, «mult_exact:ensures/2», decimal_tuple, ofExcept_ok_bind, mult_code, product_tuple,
    sign, ← Int.natCast_mul]
  apply writes_bind hw
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

open Elixir.Decimal.MultLawsTest in
theorem mult_rounded (x y : Term)
    (requires : «mult_rounded:requires/2» x y = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_rounded:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_rounded:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨hx, hy⟩, h1⟩, h2⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec hx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec hy
  simp only [Erlang.erlang.«element/2»] at h1 h2
  have z1 : c1 ≠ 0 := by intro h; subst h; simp at h1
  have z2 : c2 ≠ 0 := by intro h; subst h; simp at h2
  rw [product_tuple, Lynx.Except.ok_bind, ← Int.natCast_mul, rounded_spec, Lynx.Except.ok_bind] at hn
  obtain ⟨s, c, e, -, -, r2, r3, -, he⟩ := normal_spec hn
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at he
  obtain ⟨-, -, rfl⟩ := he
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have sign : s1 * s2 = if s1 = s2 then 1 else -1 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  have hw := context1_writes4 (Dispatcher.ofTable Erlang.program.fun_table n) _ _ (fun G =>
    ctx4_rounded (Dispatcher.ofTable Erlang.program.fun_table n) (s1 * s2) (c1 * c2) (e1 + e2) false
      (Nat.mul_ne_zero z1 z2) (fun h => by cases h) r2 r3 G)
  apply seq_writes
  simp only [Lynx.apply_eq, «mult_rounded:ensures/2», decimal_tuple, ofExcept_ok_bind, mult_code, product_tuple,
    ← Int.natCast_mul, rounded_spec, ← sign]
  apply writes_bind hw
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

end DecimalLaws
