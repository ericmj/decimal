module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.RangeCtxBase
public import DecimalLaws.RangeSort

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The flags `context/4` leaves: `merge_signals/3` merges the signals of the
rounding and of the exponent limits (`merge_eq`), `handle_error/4` records them
in a context without flags (`handle_any`), and sorted they are the signals in
the order of `flagOrder` (`sort_out`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The signals `merge_signals/3` gives for the signals `PS` of a rounding and
`ES` of the exponent limits. -/
def mergeL (PS ES : List String) : List String :=
  match ES with
  | [] => PS.reverse
  | a :: ES' => recF (a :: ES') (recF PS [])

theorem merge_eq (PS ES : List String) (hPS : PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) :
    «merge_signals/3» Term.nil (atoms PS) (atoms ES) = .ok (atoms (mergeL PS ES)) := by
  cases ES with
  | nil =>
    rcases hPS with rfl | rfl | rfl
    · simp [«merge_signals/3», mergeL]
    · simp [«merge_signals/3», Lynx.Except.guard_ok, eq_cons_nil, Erlang.lists.«reverse/1», atoms, mergeL]
    · simp [«merge_signals/3», Lynx.Except.guard_ok, eq_cons_nil, Erlang.lists.«reverse/1», atoms, mergeL]
  | cons a ES =>
    rw [atoms_cons, «merge_signals/3»]
    · simp only [reduceCtorEq, imp_self, forall_const, Lynx.Except.ok_bind, mergeL]
      rw [show (Term.nil : Term) = atoms [] from rfl, put_uniq_atoms, Lynx.Except.ok_bind,
        ← atoms_cons, put_uniq_atoms]
    all_goals (intro _ h; cases h)

theorem handle_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int}
    {TL : List String} (h : CtxR E P m emax emin TL (atoms [])) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (M : List String) (hM : okSigs M) (R : Term) (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env' E', Reach env («handle_error/4» D (atoms M) (.atom "nil") R (.map E)) (.tuple #[.atom "ok", R]) env' ∧
      ctxVal env' = .map E' ∧ CtxR E' P m emax emin TL (atoms (recF M [])) := by
  cases M with
  | nil => exact ⟨env, E, Reach.ok _ _, henv, h⟩
  | cons a L =>
    exact ⟨_, _, handle_error_r D h hP hle a L hM R env, ctxVal_put_ok env _, h.put _⟩

/-- The order `lists:sort/1` puts the signals in. -/
def flagOrder : List String := ["clamped", "inexact", "overflow", "rounded", "subnormal", "underflow"]

/-- The signals of `L` in sorted order, each once. -/
def canon (L : List String) : List String := flagOrder.filter (fun a => decide (a ∈ L))

/-- The signals the exponent limits give a nonzero result. -/
def LimSig (ES : List String) : Prop :=
  ES = [] ∨ ES = ["overflow", "inexact", "rounded"] ∨
    ES = ["underflow", "subnormal", "inexact", "rounded", "clamped"] ∨
    ES = ["underflow", "subnormal", "inexact", "rounded"] ∨ ES = ["subnormal", "rounded"] ∨ ES = ["subnormal"]

theorem sort_out (PS ES : List String) (hPS : PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"])
    (hES : LimSig ES) :
    Erlang.lists.«sort/1» (atoms (recF (mergeL PS ES) [])) = .ok (atoms (canon (PS ++ ES))) := by
  rcases hPS with rfl | rfl | rfl <;> rcases hES with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [mergeL, recF, canon, flagOrder, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, List.filter, String.reduceEq,
      or_false, false_or, or_true, true_or, decide_true, decide_false, ite_true, ite_false, List.mem_singleton,
      List.singleton_append] <;>
    first | rfl | sort_eval

end DecimalLaws
