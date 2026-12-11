module

public import Lynx
public import Erlang.lists
public import DecimalLaws.Common
public import DecimalLaws.Ctx
public import DecimalLaws.Pure

@[expose] public section

open Lynx

/-!
`lists:sort/1` of a list of atoms written out, by evaluating Lynx's merge sort
of the elements, which is structural, in the kernel (`sort_eval`).
-/

namespace DecimalLaws

/-- `lists:sort/1` of a list of atoms written out. -/
macro "sort_eval" : tactic => `(tactic| (simp only [atoms, List.map, Term.list, List.foldr]; rw [Erlang.lists.«sort/1»]; rfl))

end DecimalLaws
