module

public import Lynx
public import Elixir.DecimalLaws
public import DecimalLaws.Finite

@[expose] public section

open Lynx

/-!
`representable?/1` holds of a finite decimal with a coefficient below `10 ^ 34`
and an exponent from etiny to emax - precision + 1 of the default context.
-/

namespace DecimalLaws

open Elixir.DecimalLaws

theorem representable_spec {x : Term} (h : «representable?/1» x = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 ∧
      x = .tuple #[.integer s, .integer c, .integer e] := by
  rw [«representable?/1».eq_def] at h
  split at h
  · simp only [Term.true, Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨hf, h1⟩, h2⟩, h3⟩ := h
    obtain ⟨s, c, e, hs, he⟩ := finite_spec hf
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp only [Erlang.erlang.«</2_integers», Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers»]
      at h1 h2 h3
    have h1 := of_ite_true h1
    have h2 := of_ite_true h2
    have h3 := of_ite_true h3
    refine ⟨s, c, e, hs, ?_, h2, h3, rfl⟩
    simp only [Nat.reducePow]
    omega
  · simp at h

theorem representable_nat {s : Int} {c : Nat} {e : Int}
    (h : «representable?/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok Term.true) :
    c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 := by
  obtain ⟨s', c', e', -, l, lo, hi, q⟩ := representable_spec h
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true,
    Int.natCast_inj] at q
  obtain ⟨-, rfl, rfl⟩ := q
  exact ⟨l, lo, hi⟩

end DecimalLaws
