module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Digits

@[expose] public section

open Lynx

/-!
The structs the integer laws build and read: `new/1` on an integer gives `newT`,
the division results are `dec` structs with exponent zero, and `to_integer/1`
reads either back as sign times coefficient.
-/

namespace DecimalLaws

open Elixir.Decimal

macro "dl_maps" : tactic => `(tactic| simp only [Term.getMapKeys, List.mapM_cons, List.mapM_nil,
    List.find?_cons, Term.equalExact_eq_decide, Term.compareExact_atoms,
    Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_true, decide_false, Option.map_some,
    Option.bind_some, Option.getD_some, Option.pure_def, Option.bind_eq_bind, List.find?_nil,
    Option.map_none, Option.bind_none, Option.getD_none])

/-- The struct `Decimal.new/1` builds from an integer, in its field order. -/
abbrev newT (s : Int) (c : Nat) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "exp", .integer 0), (.atom "sign", .integer s),
    (.atom "coef", .integer c)]

/-- The sign `Decimal.new/1` gives an integer. -/
abbrev sgn (i : Int) : Int := if i < 0 then -1 else 1

theorem new_int (d : Dispatcher) (i : Int) : «new/1» d (.integer i) = .ok (newT (sgn i) i.natAbs) := by
  rw [«new/1»]
  simp only [Term.getMapKeys]
  by_cases h : i < 0 <;> simp [h, Erlang.erlang.«abs/1»]

theorem guard_tt {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "true")) body next = body () := by
  simp

theorem guard_ff {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "false")) body next = next () := by
  simp

/-- A finite `Decimal` struct as `Decimal` builds them. -/
abbrev dec (s c e : Int) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "sign", .integer s),
    (.atom "coef", .integer c), (.atom "exp", .integer e)]

theorem to_integer_newT (s : Int) (c : Nat) : «to_integer/1» (newT s c) = .ok (.integer (s * c)) := by
  rw [«to_integer/1»]
  simp only [Term.getMapKeys]
  by_cases h : c = 0
  · subst h; simp
  · split
    · rename_i heq; simp at heq; omega
    · simp

theorem to_integer_dec (s c : Int) : «to_integer/1» (dec s c 0) = .ok (.integer (s * c)) := by
  rw [«to_integer/1»]
  simp only [Term.getMapKeys]
  by_cases h : c = 0
  · subst h; simp
  · split
    · rename_i heq; simp at heq; omega
    · simp

theorem nd_le_34 (m : Nat) (h : (m : Int) < 10 ^ 34) : nd m ≤ 34 := by
  obtain ⟨n1, n2, n3⟩ := nd_int m
  by_cases c : nd m ≤ 34
  · exact c
  · rcases n3 with n3 | n3
    · omega
    · have := ipow_le (show 34 ≤ nd m - 1 by omega)
      omega

end DecimalLaws
