module

public import Lynx
public import Lynx.Modules.Erlang.erlang

@[expose] public section

open Lynx

/-!
Terms and lemmas about the Erlang runtime that the proofs of every group use,
stated without the translated code.
-/

namespace DecimalLaws

/-- A `%Decimal{}` struct with integer fields, in the field order of the
translated struct literals. -/
abbrev dec (s c e : Int) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "sign", .integer s),
    (.atom "coef", .integer c), (.atom "exp", .integer e)]

/-- Look up the keys that clause patterns match in literal maps such as `dec`,
with the given extra simp lemmas. -/
syntax "dl_maps" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| dl_maps) => `(tactic| dl_maps [])
  | `(tactic| dl_maps [$hs,*]) => `(tactic| simp only [Term.getMapKeys, List.mapM_cons, List.mapM_nil,
      List.find?_cons, Term.equalExact_eq_decide, Term.compareExact_atoms,
      Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_true, decide_false, Option.map_some,
      Option.bind_some, Option.getD_some, Option.pure_def, Option.bind_eq_bind, List.find?_nil,
      Option.map_none, Option.bind_none, Option.getD_none, $hs,*])

/-- The sign of a nonzero integer, and `1` for zero. -/
def sgn (v : Int) : Int := if v < 0 then -1 else 1

/-- A dispatcher of a program's table one level down from depth `n + 1`. -/
theorem ofTable_inner (table : Term.FunTable) (n : Nat) :
    (Dispatcher.ofTable table (n + 1)).inner = some (Dispatcher.ofTable table n) := rfl

theorem ofTable_succ (table : Term.FunTable) (n : Nat) :
    Dispatcher.ofTable table (n + 1) = Dispatcher.step table (some (Dispatcher.ofTable table n)) := rfl

theorem is_integer_spec {x : Term} (h : Erlang.erlang.«is_integer/1» x = .ok Term.true) :
    ∃ i : Int, x = .integer i := by
  cases x <;> simp [Erlang.erlang.«is_integer/1»] at h
  exact ⟨_, rfl⟩

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

-- Not `defeq` theorems, so that `simp` does not recheck the translated bodies
-- it rewrites by unfolding.
theorem guard_true {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "true")) body next = body () := id rfl

theorem guard_false {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "false")) body next = next () := id rfl

theorem guard_ite {α : Type} (c : Prop) [Decidable c] (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (if c then Term.true else Term.false)) body next =
      if c then body () else next () := by
  by_cases h : c <;> simp [h]

theorem rguard_true {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "true")) body next = body () := id rfl

theorem rguard_false {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "false")) body next = next () := id rfl

theorem rand_true (r : Result) (b : Bool) : Result.andAlso (.ok (.atom "true")) r b = r := id rfl

theorem rand_false (r : Result) (b : Bool) :
    Result.andAlso (.ok (.atom "false")) r b = .ok (.atom "false") := id rfl

theorem rok_bind (v : α) (f : α → Result β) : (Result.ok v >>= f) = f v := id rfl

theorem ofExcept_ok_bind (v : α) (f : α → Result β) : (Result.ofExcept (.ok v) >>= f) = f v := id rfl

theorem of_ite_true {p : Prop} [Decidable p]
    (h : Except.ok (if p then Term.true else Term.false) = (Except.ok (Term.atom "true") : Except Exception Term)) :
    p := by
  by_cases hp : p
  · exact hp
  · simp [hp] at h

end DecimalLaws
