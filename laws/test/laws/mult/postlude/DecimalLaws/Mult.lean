module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.MultLawsTest
public import Erlang.program
public import DecimalLaws.MultCode
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.Rounded
public import DecimalLaws.Negate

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
  rw [product_tuple, Lynx.Except.ok_bind, ← Int.natCast_mul] at hr
  have b := representable_nat hr
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «mult_exact:ensures/2», decimal_tuple, ofExcept_ok_bind, product_tuple,
    ← Int.natCast_mul]
  apply writes_bind (mult_exact_writes n s1 c1 e1 s2 c2 e2 hs1 hs2 b.1 b.2.1 b.2.2)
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

open Elixir.Decimal.MultLawsTest in
theorem mult_associative (x y z : Term)
    (requires : «mult_associative:requires/3» x y z = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_associative:ensures/3» Erlang.program.fun_table depth x y z) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_associative:requires/3», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨fx, fy⟩, fz⟩, r12⟩, r23⟩, r123⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  obtain ⟨s3, c3, e3, hs3, rfl⟩ := finite_spec fz
  rw [product_tuple, Lynx.Except.ok_bind, ← Int.natCast_mul] at r12 r23
  rw [product_tuple, Lynx.Except.ok_bind, product_tuple, Lynx.Except.ok_bind, ← Int.natCast_mul,
    ← Int.natCast_mul] at r123
  have b12 := representable_nat r12
  have b23 := representable_nat r23
  have b123 := representable_nat r123
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have L1 := mult_exact_writes n s1 c1 e1 s2 c2 e2 hs1 hs2 b12.1 b12.2.1 b12.2.2
  have L2 := mult_exact_writes n (s1 * s2) (c1 * c2) (e1 + e2) s3 c3 e3 (mult_sign_cases _ _ hs1 hs2) hs3
    b123.1 b123.2.1 b123.2.2
  have R1 := mult_exact_writes n s2 c2 e2 s3 c3 e3 hs2 hs3 b23.1 b23.2.1 b23.2.2
  have R2 := mult_exact_writes n s1 c1 e1 (s2 * s3) (c2 * c3) (e2 + e3) hs1 (mult_sign_cases _ _ hs2 hs3)
    (by rw [← Nat.mul_assoc]; exact b123.1) (by rw [← Int.add_assoc]; exact b123.2.1)
    (by rw [← Int.add_assoc]; exact b123.2.2)
  apply seq_writes
  simp only [Lynx.apply_eq, «mult_associative:ensures/3», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind L1
  apply writes_bind L2
  apply writes_bind R1
  apply writes_bind R2
  rw [Int.mul_assoc, Nat.mul_assoc, Int.add_assoc]
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

/-- `mult/2` of two finite nonzero decimals returns `rounded/1` of the exact
product when its exponent is representable. -/
theorem mult_round_writes (n : Nat) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (z1 : c1 ≠ 0) (z2 : c2 ≠ 0)
    (lo : -6176 ≤ (rnd (s1 * s2) (c1 * c2) (e1 + e2)).2.2) (hi : (rnd (s1 * s2) (c1 * c2) (e1 + e2)).2.2 ≤ 6111) :
    Writes («mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2))
      (decR (rnd (s1 * s2) (c1 * c2) (e1 + e2))) := by
  rw [mult_code, ← mult_sign s1 s2 hs1 hs2]
  exact context1_writes4 _ _ _ (fun G => ctx4_rounded (Dispatcher.ofTable Erlang.program.fun_table n) (s1 * s2)
    (c1 * c2) (e1 + e2) false (Nat.mul_ne_zero z1 z2) (fun h => by cases h) lo hi G)

open Elixir.Decimal.MultLawsTest in
theorem negated_tuple (s c e : Int) :
    «negated/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (.tuple #[.integer (-s), .integer c, .integer e]) :=
  by simp [«negated/1»]

open Elixir.Decimal.MultLawsTest in
theorem mult_negate (x y : Term)
    (requires : «mult_negate:requires/2» x y = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_negate:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_negate:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨hx, hy⟩, h1⟩, h2⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec hx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec hy
  simp only [Erlang.erlang.«element/2»] at h1 h2
  have z1 : c1 ≠ 0 := by intro h; subst h; simp at h1
  have z2 : c2 ≠ 0 := by intro h; subst h; simp at h2
  rw [product_tuple, Lynx.Except.ok_bind, ← Int.natCast_mul, rounded_spec, Lynx.Except.ok_bind] at hn
  obtain ⟨s, c, e, -, r1, r2, r3, -, he⟩ := normal_spec hn
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true,
    Int.natCast_inj] at he
  obtain ⟨-, rfl, rfl⟩ := he
  have snd : (rnd (-s1 * s2) (c1 * c2) (e1 + e2)).2 = (rnd (s1 * s2) (c1 * c2) (e1 + e2)).2 := rnd_snd _ _ _ _
  have fst : (rnd (-s1 * s2) (c1 * c2) (e1 + e2)).1 = -(rnd (s1 * s2) (c1 * c2) (e1 + e2)).1 := by
    rw [rnd_fst, rnd_fst, Int.neg_mul]
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have w1 := mult_round_writes n (-s1) c1 e1 s2 c2 e2 (by omega) hs2 z1 z2 (by rw [snd]; exact r2)
    (by rw [snd]; exact r3)
  have w2 := mult_round_writes n s1 c1 e1 s2 c2 e2 hs1 hs2 z1 z2 r2 r3
  have w3 := negate_writes n (rnd (s1 * s2) (c1 * c2) (e1 + e2)).1 _ _
    (rnd_ne_zero _ _ _ (Nat.mul_ne_zero z1 z2)) r1 r2 r3
  apply seq_writes
  simp only [Lynx.apply_eq, «mult_negate:ensures/2», negated_tuple, decimal_tuple, ofExcept_ok_bind]
  apply writes_bind w1
  apply writes_bind w2
  apply writes_bind w3
  show Writes (Result.ofExcept (Erlang.erlang.«==/2» (dec _ _ _) _)) _
  rw [fst, snd]
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

end DecimalLaws
