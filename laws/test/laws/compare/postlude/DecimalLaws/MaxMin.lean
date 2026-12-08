module

public import Lynx
public import DecimalLaws.Compare
public import DecimalLaws.Representable
public import Elixir.Decimal
public import Elixir.Decimal.CompareLawsTest
public import Erlang.program

@[expose] public section

open Lynx

/-!
`Decimal.max/2` and `Decimal.min/2` on finite decimals. With two levels of call
depth, each calls `compare/2` and passes one of its two arguments to
`context/1`: the first when `compare/2` does not order it below (for `max/2`)
or above (for `min/2`) the second, and the second otherwise (`max_code`,
`min_code`). On representable arguments `context/1` returns that argument from
any good dictionary and leaves the dictionary good (`context1_rep`), so all
three calls in a law return the same argument.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem max_code (n : Nat) (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (c1 c2 : Nat) (e1 e2 : Int) :
    ∃ r, «max/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 2)) (dec s1 c1 e1) (dec s2 c2 e2) =
        «context/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) r ∧
      ((r = dec s1 c1 e1 ∧ icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
          (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))) ≠ .lt) ∨
        (r = dec s2 c2 e2 ∧ icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
          (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))) ≠ .gt)) := by
  rw [ofTable_succ _ (n + 1), «max/2».eq_def]
  dsimp only [Dispatcher.step]
  cmp_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp only [ordAtom, Lynx.Result.ok_bind]
  · exact ⟨_, rfl, .inr ⟨rfl, by decide⟩⟩
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      simp only [Erlang.erlang.«/=/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«>/2_integers»,
        Erlang.erlang.«</2_integers», Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Int.reduceEq, Int.reduceNeg,
        ↓reduceIte, Term.«true», Term.«false»] <;>
      (try (by_cases h : e2 < e1 <;> simp only [h, ↓reduceIte, Lynx.Result.ok_bind])) <;>
      (try (by_cases h : e1 < e2 <;> simp only [h, ↓reduceIte, Lynx.Result.ok_bind])) <;>
      first | exact ⟨_, rfl, .inl ⟨rfl, by decide⟩⟩ | exact ⟨_, rfl, .inr ⟨rfl, by decide⟩⟩
  · exact ⟨_, rfl, .inl ⟨rfl, by decide⟩⟩

theorem min_code (n : Nat) (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (c1 c2 : Nat) (e1 e2 : Int) :
    ∃ r, «min/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 2)) (dec s1 c1 e1) (dec s2 c2 e2) =
        «context/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) r ∧
      ((r = dec s1 c1 e1 ∧ icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
          (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))) ≠ .gt) ∨
        (r = dec s2 c2 e2 ∧ icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
          (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))) ≠ .lt)) := by
  rw [ofTable_succ _ (n + 1), «min/2».eq_def]
  dsimp only [Dispatcher.step]
  cmp_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp only [ordAtom, Lynx.Result.ok_bind]
  · exact ⟨_, rfl, .inl ⟨rfl, by decide⟩⟩
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      simp only [Erlang.erlang.«/=/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«>/2_integers»,
        Erlang.erlang.«</2_integers», Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Int.reduceEq, Int.reduceNeg,
        ↓reduceIte, Term.«true», Term.«false»] <;>
      (try (by_cases h : e2 < e1 <;> simp only [h, ↓reduceIte, Lynx.Result.ok_bind])) <;>
      (try (by_cases h : e1 < e2 <;> simp only [h, ↓reduceIte, Lynx.Result.ok_bind])) <;>
      first | exact ⟨_, rfl, .inl ⟨rfl, by decide⟩⟩ | exact ⟨_, rfl, .inr ⟨rfl, by decide⟩⟩
  · exact ⟨_, rfl, .inr ⟨rfl, by decide⟩⟩

theorem member_fst (a b : Term) : Erlang.lists.«member/2» a (.list [a, b]) = .ok Term.true := by
  simp [Erlang.lists.«member/2», Term.equalExact_eq_decide, Term.compareExact_self]

theorem member_snd (a b : Term) : Erlang.lists.«member/2» b (.list [a, b]) = .ok Term.true := by
  simp only [Erlang.lists.«member/2»]
  split <;> simp [Term.equalExact_eq_decide, Term.compareExact_self]

theorem icmp_self (a : Int) : icmp a a = .eq := by simp [icmp]

theorem icmp_ne_lt (a b : Int) : icmp a b ≠ .lt ↔ b ≤ a := by
  simp only [icmp]
  (repeat' split) <;> simp <;> omega

theorem icmp_swap_gt (a b : Int) (h : icmp a b ≠ .gt) : icmp b a ≠ .lt :=
  (icmp_ne_lt b a).mpr ((icmp_ne_gt a b).mp h)

theorem icmp_swap_lt (a b : Int) (h : icmp a b ≠ .lt) : icmp b a ≠ .gt :=
  (icmp_ne_gt b a).mpr ((icmp_ne_lt a b).mp h)

theorem ne_lt_atom (o : Ordering) :
    Erlang.erlang.«/=/2» (ordAtom o) (.atom "lt") = .ok (if o = .lt then .atom "false" else .atom "true") := by
  cases o <;> simp [ordAtom, Erlang.erlang.«/=/2»]

open Elixir.Decimal.CompareLawsTest in
theorem max_value (x y : Term) (requires : «max_value:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «max_value:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  simp only [«max_value:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨s1, c1, e1, hs1, lt1, lo1, hi1, rfl⟩ := representable_spec requires.1
  obtain ⟨s2, c2, e2, hs2, lt2, lo2, hi2, rfl⟩ := representable_spec requires.2
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  obtain ⟨r, hr, hsel⟩ := max_code n s1 s2 hs1 hs2 c1 c2 e1 e2
  apply seq_writes
  simp only [Lynx.apply_eq, «max_value:ensures/2», decimal_tuple, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, hr]
  rcases hsel with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · have ho' := icmp_swap_lt _ _ ho
    apply writes_bind (context1_rep _ s1 c1 e1 lt1 lo1 hi1)
    rw [member_fst]
    simp only [Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Term.«true», bind_assoc]
    apply writes_bind (context1_rep _ s1 c1 e1 lt1 lo1 hi1)
    simp only [value_compare_code, icmp_self, ne_lt_atom, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      reduceCtorEq, ↓reduceIte]
    apply writes_bind (context1_rep _ s1 c1 e1 lt1 lo1 hi1)
    simp only [value_compare_code, ne_lt_atom, ho, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, ↓reduceIte]
    exact writes_ok _
  · have ho' := icmp_swap_gt _ _ ho
    apply writes_bind (context1_rep _ s2 c2 e2 lt2 lo2 hi2)
    rw [member_snd]
    simp only [Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Term.«true», bind_assoc]
    apply writes_bind (context1_rep _ s2 c2 e2 lt2 lo2 hi2)
    simp only [value_compare_code, ne_lt_atom, ho', Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      ↓reduceIte]
    apply writes_bind (context1_rep _ s2 c2 e2 lt2 lo2 hi2)
    simp only [value_compare_code, icmp_self, ne_lt_atom, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      reduceCtorEq, ↓reduceIte]
    exact writes_ok _

open Elixir.Decimal.CompareLawsTest in
theorem min_value (x y : Term) (requires : «min_value:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «min_value:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  simp only [«min_value:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨s1, c1, e1, hs1, lt1, lo1, hi1, rfl⟩ := representable_spec requires.1
  obtain ⟨s2, c2, e2, hs2, lt2, lo2, hi2, rfl⟩ := representable_spec requires.2
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  obtain ⟨r, hr, hsel⟩ := min_code n s1 s2 hs1 hs2 c1 c2 e1 e2
  apply seq_writes
  simp only [Lynx.apply_eq, «min_value:ensures/2», decimal_tuple, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, hr]
  rcases hsel with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · have ho' := icmp_swap_gt _ _ ho
    apply writes_bind (context1_rep _ s1 c1 e1 lt1 lo1 hi1)
    rw [member_fst]
    simp only [Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Term.«true», bind_assoc]
    apply writes_bind (context1_rep _ s1 c1 e1 lt1 lo1 hi1)
    simp only [value_compare_code, icmp_self, ne_gt_atom, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      reduceCtorEq, ↓reduceIte]
    apply writes_bind (context1_rep _ s1 c1 e1 lt1 lo1 hi1)
    simp only [value_compare_code, ne_gt_atom, ho, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, ↓reduceIte]
    exact writes_ok _
  · have ho' := icmp_swap_lt _ _ ho
    apply writes_bind (context1_rep _ s2 c2 e2 lt2 lo2 hi2)
    rw [member_snd]
    simp only [Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Term.«true», bind_assoc]
    apply writes_bind (context1_rep _ s2 c2 e2 lt2 lo2 hi2)
    simp only [value_compare_code, ne_gt_atom, ho', Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      ↓reduceIte]
    apply writes_bind (context1_rep _ s2 c2 e2 lt2 lo2 hi2)
    simp only [value_compare_code, icmp_self, ne_gt_atom, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      reduceCtorEq, ↓reduceIte]
    exact writes_ok _

end DecimalLaws
