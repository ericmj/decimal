module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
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

/-- The struct `Decimal.new/1` builds from an integer, in its field order. -/
abbrev newT (s : Int) (c : Nat) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "exp", .integer 0), (.atom "sign", .integer s),
    (.atom "coef", .integer c)]

theorem new_int (d : Dispatcher) (i : Int) : «new/1» d (.integer i) = .ok (newT (sgn i) i.natAbs) := by
  rw [«new/1»]
  simp only [Term.getMapKeys]
  by_cases h : i < 0 <;> simp [h, sgn, Erlang.erlang.«abs/1»]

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

end DecimalLaws
