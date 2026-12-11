module

public import Lynx
public import Elixir.DecimalLaws
public import DecimalLaws.Common

@[expose] public section

open Lynx

/-!
The decimals the laws build: `finite?/1` holds of a tuple of a sign, a natural
coefficient and an integer exponent, and `decimal/1` builds the struct `dec`
from it.
-/

namespace DecimalLaws

open Elixir.DecimalLaws

theorem finite_spec {x : Term} (h : «finite?/1» x = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ x = .tuple #[.integer s, .integer c, .integer e] := by
  unfold «finite?/1» at h
  split at h
  · rename_i a b c
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hb0⟩, hc⟩ := h
    cases b <;> simp [Erlang.erlang.«is_integer/1»] at hb
    cases c <;> simp [Erlang.erlang.«is_integer/1»] at hc
    rename_i n m
    simp only [Erlang.erlang.«>=/2_integers»] at hb0
    have n0 : 0 ≤ n := by by_cases h : 0 ≤ n <;> simp [h] at hb0; exact h
    cases a <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
      Term.Compare.compareStep] at ha
    rename_i a
    refine ⟨a, n.toNat, m, by omega, ?_⟩
    simp [Int.toNat_of_nonneg n0]
  · simp at h

theorem decimal_tuple (s c e : Int) :
    «decimal/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (dec s c e) := id rfl

end DecimalLaws
