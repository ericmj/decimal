module

public import DecimalLaws.Digits
public import Elixir.Decimal.CompareLawsTest
public import Elixir.DecimalLaws
public import Erlang.program

@[expose] public section

open Lynx

/-!
`Decimal.compare/2` on finite decimals, and the laws relating it to the exact
order of their values and to `equal?/2`, `lt?/2`, `gt?/2`, `lte?/2` and
`gte?/2`, its antisymmetry and transitivity, and `positive?/1` and
`negative?/1` against zero. `compare_code` shows `compare/2` returns the order
`icmp` of the two coefficients aligned at the smaller exponent, which is how the
test module's `value_compare/2` orders them too. Transitivity aligns all three
decimals at their smallest exponent (`align_le`).

`compare/2` takes a dispatcher because it may call itself through `decimal/1`
and may raise through the process dictionary on NaN. Finite decimals reach
neither, but the clause match needs one level of call depth, so the laws are
proven at every depth from 1.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The `%Decimal{}` struct with the given fields. -/
@[reducible] def dec (s c e : Int) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "sign", .integer s),
    (.atom "coef", .integer c), (.atom "exp", .integer e)]

/-- Look up the keys that clause patterns match in `dec` structs. -/
macro "dl_maps" : tactic => `(tactic| simp only [Term.getMapKeys, List.mapM_cons, List.mapM_nil,
    List.find?_cons, Term.equalExact_eq_decide, Term.compareExact_atoms,
    Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_true, decide_false, Option.map_some,
    Option.bind_some, Option.getD_some, Option.pure_def, Option.bind_eq_bind, Bool.cond_true,
    Bool.cond_false, Int.natCast_zero, Lynx.Result.pure_eq_ok])

meta section
open Lean Elab Tactic in
/-- Case on the first `tb` condition in the goal of a `Result` computation. -/
elab "cmp_split" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := tgt.find? (·.isAppOfArity ``DecimalLaws.tb 2) | throwError "no tb left"
  let stx ← Lean.Elab.Term.exprToSyntax (e.getArg! 0)
  evalTactic (← `(tactic| by_cases htb : $stx <;>
    simp only [DecimalLaws.tb_of_pos, DecimalLaws.tb_of_neg, htb, not_false_eq_true,
      DecimalLaws.rguard_true, DecimalLaws.rguard_false, DecimalLaws.rand_true, DecimalLaws.rand_false,
      Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Lynx.Result.pure_eq_ok, Lynx.Result.tryWith_ok,
      DecimalLaws.eqx_atom, String.reduceEq, DecimalLaws.tb_false, DecimalLaws.tb_true,
      DecimalLaws.neg_int, Int.neg_neg]))
end

/-- Close a goal `ok atom = ok (ordAtom (icmp x y))` from the facts in context. -/
macro "cmp_close" : tactic => `(tactic| (
  simp only [icmp]; (repeat' split) <;>
    simp only [ordAtom, Lynx.Result.ok.injEq, Term.atom.injEq, String.reduceEq, not_true_eq_false,
      Int.zero_mul, Int.mul_zero] at * <;> omega))

/-- Nonzero decimals of the same sign: the clauses on equal exponents, on close
exponents and on adjusted exponents. -/
theorem cmp_same (D D' : Dispatcher) (hD : D.inner = some D') (s : Int) (hs : s = 1 ∨ s = -1)
    (k1 k2 : Nat) (e1 e2 : Int) :
    «compare/2» D (dec s (k1 + 1 : Nat) e1) (dec s (k2 + 1 : Nat) e2) =
      .ok (ordAtom (icmp (s * ((k1 + 1 : Nat) * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
        (s * ((k2 + 1 : Nat) * ((10 ^ (e2 - e1).toNat : Nat) : Int))))) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  obtain ⟨L1, hL1, d1⟩ := coef_length_code (k1 + 1) (by omega)
  obtain ⟨L2, hL2, d2⟩ := coef_length_code (k2 + 1) (by omega)
  rw [«compare/2».eq_def]
  rcases hs with rfl | rfl <;> dl_maps <;>
  simp only [eqx_int, lt_int, le_int, eq_int, sub_int, add_int, neg_int, add_align_code, hL1, hL2,
    Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind] <;>
  (repeat' cmp_split)
  all_goals (simp only [icmp]; (repeat' split) <;>
    simp only [ordAtom, Lynx.Result.ok.injEq, Term.atom.injEq, String.reduceEq, not_true_eq_false,
      Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one] at *)
  all_goals first
    | omega
    | (have := adj_lt _ _ _ _ e1 e2 d1 d2 (by omega); omega)
    | (have := adj_lt _ _ _ _ e2 e1 d2 d1 (by omega); omega)

theorem compare_code (D D' : Dispatcher) (hD : D.inner = some D') (s1 s2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (c1 c2 : Nat) (e1 e2 : Int) :
    «compare/2» D (dec s1 c1 e1) (dec s2 c2 e2) =
      .ok (ordAtom (icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
        (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))))) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rcases c1 with _ | k1 <;> rcases c2 with _ | k2
  · rw [«compare/2».eq_def]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> dl_maps <;> cmp_close
  · have := pos_term k2 (e2 - e1).toNat
    rw [«compare/2».eq_def]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> dl_maps <;> cmp_close
  · have := pos_term k1 (e1 - e2).toNat
    rw [«compare/2».eq_def]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> dl_maps <;> cmp_close
  · have := pos_term k1 (e1 - e2).toNat
    have := pos_term k2 (e2 - e1).toNat
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact cmp_same _ D' rfl 1 (.inl rfl) k1 k2 e1 e2
    · rw [«compare/2».eq_def]; dl_maps; cmp_close
    · rw [«compare/2».eq_def]; dl_maps; cmp_close
    · exact cmp_same _ D' rfl (-1) (.inr rfl) k1 k2 e1 e2

theorem test_pow10_code (n : Nat) :
    Elixir.DecimalLaws.«pow10/1» (.integer n) = .ok (.integer ((10 ^ n : Nat) : Int)) := by
  induction n with
  | zero => rw [Elixir.DecimalLaws.«pow10/1».eq_def]; rfl
  | succ n ih =>
    rw [Elixir.DecimalLaws.«pow10/1».eq_def]
    simp only [gt_int, guard_tb, show (0 : Int) < ((n + 1 : Nat) : Int) by omega, ↓reduceIte, sub_int,
      Lynx.Except.ok_bind]
    rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega]
    simp only [ih, Lynx.Except.ok_bind, mul_int, Nat.pow_succ, Int.natCast_mul, Except.ok.injEq,
      Term.integer.injEq]
    omega

theorem value_compare_code (s1 s2 : Int) (c1 c2 : Nat) (e1 e2 : Int) :
    Elixir.DecimalLaws.«value_compare/2» (dec s1 c1 e1) (dec s2 c2 e2) =
      .ok (ordAtom (icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
        (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))))) := by
  rw [Elixir.DecimalLaws.«value_compare/2»]
  dl_maps
  simp only [min_int, mul_int, sub_int, Lynx.Except.ok_bind]
  rw [show e1 - min e1 e2 = ((e1 - e2).toNat : Int) by omega,
    show e2 - min e1 e2 = ((e2 - e1).toNat : Int) by omega]
  simp only [test_pow10_code, Lynx.Except.ok_bind, mul_int, Elixir.DecimalLaws.«integer_compare/2»,
    lt_int, gt_int, guard_tb, Lynx.Except.pure_eq_ok, icmp]
  rw [Int.mul_assoc, Int.mul_assoc]
  (repeat' split) <;> simp only [ordAtom, Except.ok.injEq, Term.atom.injEq, String.reduceEq] <;> omega

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem finite_spec {x : Term} (h : «finite?/1» x = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ x = .tuple #[.integer s, .integer c, .integer e] := by
  rw [«finite?/1».eq_def] at h
  split at h
  · rename_i s c e
    simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨hs, hc⟩, hge⟩, he⟩ := h
    cases c <;> simp [Erlang.erlang.«is_integer/1»] at hc
    cases e <;> simp [Erlang.erlang.«is_integer/1»] at he
    rename_i ci ei
    simp only [ge_int] at hge
    have ci0 : 0 ≤ ci := by
      by_cases h0 : 0 ≤ ci
      · exact h0
      · simp [tb_of_neg h0] at hge
    cases s <;> simp [Term.isMember] at hs
    rename_i si
    refine ⟨si, ci.toNat, ei, by omega, ?_⟩
    rw [Int.toNat_of_nonneg ci0]
  · simp at h

theorem test_decimal_code (s c e : Int) :
    Elixir.DecimalLaws.«decimal/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (dec s c e) := id rfl

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem requires_spec {x y : Term}
    (h : Lynx.Except.andAlso («finite?/1» x) («finite?/1» y) true = .ok Term.true) :
    (∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ x = .tuple #[.integer s, .integer c, .integer e]) ∧
      (∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ y = .tuple #[.integer s, .integer c, .integer e]) := by
  simp only [Term.«true», Except.andAlso_eq_true] at h
  exact ⟨finite_spec h.1, finite_spec h.2⟩

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem compare_value (x y : Term) (requires : «compare_value:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «compare_value:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨⟨s1, c1, e1, hs1, rfl⟩, ⟨s2, c2, e2, hs2, rfl⟩⟩ := requires_spec requires
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «compare_value:ensures/2», test_decimal_code, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, value_compare_code,
    ordAtom_eq_self, Lynx.sequential_ok]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem equal_compare (x y : Term) (requires : «equal_compare:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «equal_compare:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨⟨s1, c1, e1, hs1, rfl⟩, ⟨s2, c2, e2, hs2, rfl⟩⟩ := requires_spec requires
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «equal_compare:ensures/2», test_decimal_code, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, Elixir.Decimal.«equal?/2», Elixir.Decimal.«eq?/2»]
  dl_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp [ordAtom, Erlang.erlang.«==/2»]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem lt_compare (x y : Term) (requires : «lt_compare:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «lt_compare:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨⟨s1, c1, e1, hs1, rfl⟩, ⟨s2, c2, e2, hs2, rfl⟩⟩ := requires_spec requires
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «lt_compare:ensures/2», test_decimal_code, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, Elixir.Decimal.«lt?/2»]
  dl_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp [ordAtom, Erlang.erlang.«==/2»]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem gt_compare (x y : Term) (requires : «gt_compare:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «gt_compare:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨⟨s1, c1, e1, hs1, rfl⟩, ⟨s2, c2, e2, hs2, rfl⟩⟩ := requires_spec requires
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «gt_compare:ensures/2», test_decimal_code, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, Elixir.Decimal.«gt?/2»]
  dl_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp [ordAtom, Erlang.erlang.«==/2»]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem lte_compare (x y : Term) (requires : «lte_compare:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «lte_compare:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨⟨s1, c1, e1, hs1, rfl⟩, ⟨s2, c2, e2, hs2, rfl⟩⟩ := requires_spec requires
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «lte_compare:ensures/2», test_decimal_code, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, Elixir.Decimal.«lte?/2»]
  dl_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp [ordAtom, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem gte_compare (x y : Term) (requires : «gte_compare:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «gte_compare:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨⟨s1, c1, e1, hs1, rfl⟩, ⟨s2, c2, e2, hs2, rfl⟩⟩ := requires_spec requires
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «gte_compare:ensures/2», test_decimal_code, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, Elixir.Decimal.«gte?/2»]
  dl_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp [ordAtom, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]

theorem opposite_icmp (a b : Int) :
    Elixir.Decimal.CompareLawsTest.«opposite/1» (ordAtom (icmp b a)) = .ok (ordAtom (icmp a b)) := by
  simp only [icmp]
  (repeat' split) <;> first | omega | rfl

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem compare_antisymmetric (x y : Term)
    (requires : «compare_antisymmetric:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «compare_antisymmetric:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨⟨s1, c1, e1, hs1, rfl⟩, ⟨s2, c2, e2, hs2, rfl⟩⟩ := requires_spec requires
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «compare_antisymmetric:ensures/2», test_decimal_code, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2,
    compare_code _ _ (ofTable_inner _ n) s2 s1 hs2 hs1, opposite_icmp, ordAtom_eq_self, Lynx.sequential_ok]

/-- Two decimals aligned at the smaller of their exponents are in the order of
the same decimals aligned at any exponent at most both. -/
theorem align_le (s1 s2 : Int) (c1 c2 : Nat) (e1 e2 m : Int) (h1 : m ≤ e1) (h2 : m ≤ e2) :
    s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)) ≤ s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)) ↔
      s1 * (c1 * ((10 ^ (e1 - m).toNat : Nat) : Int)) ≤ s2 * (c2 * ((10 ^ (e2 - m).toNat : Nat) : Int)) := by
  have hk1 : (e1 - m).toNat = (e1 - e2).toNat + (min e1 e2 - m).toNat := by omega
  have hk2 : (e2 - m).toNat = (e2 - e1).toNat + (min e1 e2 - m).toNat := by omega
  have hp : (0 : Int) < ((10 ^ (min e1 e2 - m).toNat : Nat) : Int) := by
    have : 0 < 10 ^ (min e1 e2 - m).toNat := Nat.pow_pos (by decide)
    omega
  rw [hk1, hk2, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul]
  generalize ((10 ^ (min e1 e2 - m).toNat : Nat) : Int) = P at hp
  have e : ∀ a b c : Int, a * (b * (c * P)) = a * (b * c) * P := by
    intro a b c; simp only [Int.mul_assoc]
  rw [e, e]
  exact (Int.mul_le_mul_right hp).symm

theorem icmp_ne_gt (a b : Int) : icmp a b ≠ .gt ↔ a ≤ b := by
  simp only [icmp]
  (repeat' split) <;> simp <;> omega

theorem ne_gt_atom (o : Ordering) :
    Erlang.erlang.«/=/2» (ordAtom o) (.atom "gt") = .ok (if o = .gt then .atom "false" else .atom "true") := by
  cases o <;> simp [ordAtom, Erlang.erlang.«/=/2»]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem compare_transitive (x y z : Term)
    (requires : «compare_transitive:requires/3» x y z = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «compare_transitive:ensures/3» Erlang.program.fun_table depth x y z) =
        Lynx.Outcome.ok Term.true := by
  simp only [«compare_transitive:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hx, hy⟩, hz⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec hx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec hy
  obtain ⟨s3, c3, e3, hs3, rfl⟩ := finite_spec hz
  refine from_depth_one fun n => ?_
  have m1 : min (min e1 e2) e3 ≤ e1 := by omega
  have m2 : min (min e1 e2) e3 ≤ e2 := by omega
  have m3 : min (min e1 e2) e3 ≤ e3 := by omega
  have k12 := (icmp_ne_gt _ _).trans (align_le s1 s2 c1 c2 e1 e2 _ m1 m2)
  have k23 := (icmp_ne_gt _ _).trans (align_le s2 s3 c2 c3 e2 e3 _ m2 m3)
  have k13 := (icmp_ne_gt _ _).trans (align_le s1 s3 c1 c3 e1 e3 _ m1 m3)
  simp only [Lynx.apply_eq, «compare_transitive:ensures/3», test_decimal_code, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2,
    compare_code _ _ (ofTable_inner _ n) s2 s3 hs2 hs3, compare_code _ _ (ofTable_inner _ n) s1 s3 hs1 hs3,
    ne_gt_atom]
  generalize icmp (s1 * _) (s2 * _) = o12 at k12 ⊢
  generalize icmp (s2 * _) (s3 * _) = o23 at k23 ⊢
  generalize icmp (s1 * _) (s3 * _) = o13 at k13 ⊢
  generalize s1 * _ = v1 at k12 k13
  generalize s2 * _ = v2 at k12 k23
  generalize s3 * _ = v3 at k13 k23
  by_cases a : o12 = .gt <;> by_cases b : o23 = .gt <;>
    simp only [a, b, ↓reduceIte, rand_true, rand_false, Lynx.Result.ok_bind, Lynx.Result.pure_eq_ok,
      Lynx.sequential_ok, Term.«true»]
  have c : ¬o13 = .gt := k13.mpr (Int.le_trans (k12.mp a) (k23.mp b))
  simp only [c, ↓reduceIte]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem value_compare_zero (s : Int) (c : Nat) (e : Int) :
    «value_compare/2» (dec s c e)
        (.map [(.atom "exp", .integer 0), (.atom "__struct__", .atom "Elixir.Decimal"),
          (.atom "sign", .integer 1), (.atom "coef", .integer 0)]) =
      .ok (ordAtom (icmp (s * (c * ((10 ^ (e - 0).toNat : Nat) : Int))) 0)) := by
  rw [«value_compare/2»]
  dl_maps
  simp only [min_int, mul_int, sub_int, Lynx.Except.ok_bind]
  rw [show e - min e 0 = ((e - 0).toNat : Int) by omega,
    show 0 - min e 0 = ((0 - e).toNat : Int) by omega]
  simp only [test_pow10_code, Lynx.Except.ok_bind, mul_int, «integer_compare/2»,
    lt_int, gt_int, guard_tb, Lynx.Except.pure_eq_ok, icmp]
  rw [Int.mul_assoc]
  (repeat' split) <;> simp only [ordAtom, Except.ok.injEq, Term.atom.injEq, String.reduceEq] <;> omega

theorem eq_atoms (a b : String) :
    Erlang.erlang.«==/2» (.atom a) (.atom b) = .ok (if a = b then Term.true else Term.false) := by
  by_cases h : a = b
  · subst h; simp [Erlang.erlang.«==/2»]
  · simp [Erlang.erlang.«==/2», h]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem positive_value (x : Term) (requires : «positive_value:requires/1» x = .ok Term.true) :
    «positive_value:ensures/1» x = .ok Term.true := by
  obtain ⟨s, c, e, hs, rfl⟩ := finite_spec requires
  simp only [«positive_value:ensures/1», test_decimal_code, Lynx.Except.ok_bind, value_compare_zero]
  rcases c with _ | k
  · rcases hs with rfl | rfl <;> simp only [Elixir.Decimal.«positive?/1»] <;> dl_maps <;>
      simp [ordAtom, icmp, Erlang.erlang.«==/2»]
  · have := pos_term k (e - 0).toNat
    rcases hs with rfl | rfl <;> simp only [Elixir.Decimal.«positive?/1»] <;> dl_maps <;>
      simp only [icmp] <;> (repeat' split) <;> first | omega | simp [ordAtom, Erlang.erlang.«==/2»]

open Elixir.Decimal.CompareLawsTest Elixir.DecimalLaws in
theorem negative_value (x : Term) (requires : «negative_value:requires/1» x = .ok Term.true) :
    «negative_value:ensures/1» x = .ok Term.true := by
  obtain ⟨s, c, e, hs, rfl⟩ := finite_spec requires
  simp only [«negative_value:ensures/1», test_decimal_code, Lynx.Except.ok_bind, value_compare_zero]
  rcases c with _ | k
  · rcases hs with rfl | rfl <;> simp only [Elixir.Decimal.«negative?/1»] <;> dl_maps <;>
      simp [ordAtom, icmp, Erlang.erlang.«==/2»]
  · have := pos_term k (e - 0).toNat
    rcases hs with rfl | rfl <;> simp only [Elixir.Decimal.«negative?/1»] <;> dl_maps <;>
      simp only [icmp] <;> (repeat' split) <;> first | omega | simp [ordAtom, Erlang.erlang.«==/2»]

end DecimalLaws
