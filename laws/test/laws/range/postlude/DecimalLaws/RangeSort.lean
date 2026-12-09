module

public import Lynx
public import Erlang.lists
public import DecimalLaws.Common
public import DecimalLaws.Ctx
public import DecimalLaws.Pure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`lists:sort/1` of a list of atoms written out, by unfolding the merge sort one
call at a time and deciding the atom comparisons (`sort_eval`).
-/

namespace DecimalLaws

theorem ge_atoms (a b : String) : Erlang.erlang.«>=/2» (.atom a) (.atom b) =
    .ok (if (Ord.compare a b).isGE then Term.true else Term.false) := by
  simp only [Erlang.erlang.«>=/2», Term.compare_atoms]

theorem le_atoms (a b : String) : Erlang.erlang.«=</2» (.atom a) (.atom b) =
    .ok (if (Ord.compare a b).isLE then Term.true else Term.false) := by
  simp only [Erlang.erlang.«=</2», Term.compare_atoms]

theorem gt_atoms (a b : String) : Erlang.erlang.«>/2» (.atom a) (.atom b) =
    .ok (if (Ord.compare a b).isGT then Term.true else Term.false) := by
  simp only [Erlang.erlang.«>/2», Term.compare_atoms]

theorem lt_atoms (a b : String) : Erlang.erlang.«</2» (.atom a) (.atom b) =
    .ok (if (Ord.compare a b).isLT then Term.true else Term.false) := by
  simp only [Erlang.erlang.«</2», Term.compare_atoms]

theorem guard_T {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok Term.true) body next = body () := id rfl

theorem guard_F {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok Term.false) body next = next () := id rfl

/-- The unfolding lemmas `sort_step` rewrites with, generated here so that the
tactic can name them. -/
theorem lists_eqs_realized : True := by
  have := @Erlang.lists.«split_1/5».eq_def
  have := @Erlang.lists.«split_1_1/6».eq_def
  have := @Erlang.lists.«split_2/5».eq_def
  have := @Erlang.lists.«split_2_1/6».eq_def
  have := @Erlang.lists.«rmergel/2».eq_def
  have := @Erlang.lists.«mergel/2».eq_def
  have := @Erlang.lists.«rmerge3_1/6».eq_def
  have := @Erlang.lists.«rmerge2_1/4».eq_def
  have := @Erlang.lists.«merge3_1/6».eq_def
  have := @Erlang.lists.«merge2_1/4».eq_def
  have := @Erlang.lists.«rmerge3_2/6».eq_def
  have := @Erlang.lists.«rmerge2_2/5».eq_def
  have := @Erlang.lists.«merge3_2/6».eq_def
  have := @Erlang.lists.«merge2_2/5».eq_def
  have := @Erlang.lists.«merge3_12_3/6».eq_def
  have := @Erlang.lists.«merge3_21_3/6».eq_def
  have := @Erlang.lists.«rmerge3_12_3/6».eq_def
  have := @Erlang.lists.«rmerge3_21_3/6».eq_def
  have := @Erlang.lists.«sort_1/3».eq_def
  trivial

/-- Decide the comparisons and reduce the guards and matches of the sort. -/
macro "sort_simp" : tactic => `(tactic| try (simp (config := {decide := true}) only [eq_atoms, boolT, ge_atoms,
    le_atoms, gt_atoms, lt_atoms, guard_ite, guard_T, guard_F, ite_true, ite_false, ↓reduceIte, Lynx.Except.ok_bind,
    Lynx.Except.pure_eq_ok, Term.list, List.foldr, Erlang.lists.«reverse/2», bind, Except.bind]))

/-- Unfold the next call of the sort. -/
macro "sort_step" : tactic => `(tactic| first
  | rw [Erlang.lists.«split_1/5».eq_def]
  | rw [Erlang.lists.«split_1_1/6».eq_def]
  | rw [Erlang.lists.«split_2/5».eq_def]
  | rw [Erlang.lists.«split_2_1/6».eq_def]
  | rw [Erlang.lists.«rmergel/2».eq_def]
  | rw [Erlang.lists.«mergel/2».eq_def]
  | rw [Erlang.lists.«rmerge3_1/6».eq_def]
  | rw [Erlang.lists.«rmerge2_1/4».eq_def]
  | rw [Erlang.lists.«merge3_1/6».eq_def]
  | rw [Erlang.lists.«merge2_1/4».eq_def]
  | rw [Erlang.lists.«rmerge3_2/6».eq_def]
  | rw [Erlang.lists.«rmerge2_2/5».eq_def]
  | rw [Erlang.lists.«merge3_2/6».eq_def]
  | rw [Erlang.lists.«merge2_2/5».eq_def]
  | rw [Erlang.lists.«merge3_12_3/6».eq_def]
  | rw [Erlang.lists.«merge3_21_3/6».eq_def]
  | rw [Erlang.lists.«rmerge3_12_3/6».eq_def]
  | rw [Erlang.lists.«rmerge3_21_3/6».eq_def]
  | rw [Erlang.lists.«sort_1/3».eq_def])

/-- Close the goals the match reductions leave, that a pattern the list
doesn't have doesn't match it. -/
macro "side_close" : tactic => `(tactic| all_goals try (intros; (first | contradiction | (injections; done) | (simp_all; done) | (injections <;> simp_all; done))))

/-- `lists:sort/1` of a list of atoms written out. -/
macro "sort_eval" : tactic => `(tactic| (simp only [atoms, List.map, Term.list, List.foldr]; rw [Erlang.lists.«sort/1»]; sort_simp; side_close; repeat (sort_step; sort_simp; side_close)))

end DecimalLaws
