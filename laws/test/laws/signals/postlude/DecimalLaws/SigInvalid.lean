module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SignalsLawsTest
public import Erlang.program
public import DecimalLaws.SigWith
public import DecimalLaws.Finite

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Under a context without traps, an invalid operation or a division by zero
returns its result, NaN or a signed infinity, and leaves its signal as the only
flag: each operation reaches `error/4`, which records the untrapped signal
(`signal_leaves`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SignalsLawsTest

theorem invalid_add_infinities (s : Term)
    (requires : «invalid_add_infinities:requires/1» s = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «invalid_add_infinities:ensures/1» Erlang.program.fun_table depth s) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«invalid_add_infinities:requires/1», Except.ok.injEq] at requires
  have hs := sign_spec requires
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «invalid_add_infinities:ensures/1», pure_bind]
  rcases hs with rfl | rfl
  all_goals
    refine seq_untrapped (n + 2) _ ?_ (.list [.atom "invalid_operation"]) _ _ _ ?body
      (sort_one "invalid_operation") ?k
    case body =>
      intro env E hE henv
      have n1 : Erlang.erlang.«-/1» (.integer 1) = .ok (.integer (-1)) := rfl
      have n2 : Erlang.erlang.«-/1» (.integer (-1)) = .ok (.integer 1) := rfl
      simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-invalid_add_infinities:ensures/1-fun-0-/0».call,
        «-invalid_add_infinities:ensures/1-fun-0-/1», «infinity/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok,
        rok_bind, n1, n2]
      rw [«add/2».eq_def]
      dsimp only [Dispatcher.step]
      dl_maps
      have q1 : Erlang.erlang.«=:=/2» (.integer (-1)) (.integer 1) = .ok Term.false := rfl
      have q2 : Erlang.erlang.«=:=/2» (.integer 1) (.integer (-1)) = .ok Term.false := rfl
      try simp only [Term.atom.injEq, String.reduceEq, List.cons.injEq, reduceCtorEq, imp_self, false_and, and_false,
        forall_const, and_true, true_and, q1, q2, Result.ofExcept_ok, Term.false, rguard_false]
      rw [ofTable_succ]
      dsimp only [Dispatcher.step]
      refine signal_leaves _ hE _ _ _ env henv _ ?_
      rfl
    case k => rfl


theorem division_by_zero (x e : Term)
    (requires : «division_by_zero:requires/2» x e = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «division_by_zero:ensures/2» Erlang.program.fun_table depth x e) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«division_by_zero:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨fx, hc⟩, he⟩ := requires
  obtain ⟨s, c, e0, hs, rfl⟩ := finite_spec fx
  obtain ⟨i, rfl⟩ := is_integer_spec he
  simp [Erlang.erlang.«element/2», cmp_ne, boolT] at hc
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «division_by_zero:ensures/2», pure_bind]
  rcases hs with rfl | rfl
  all_goals
    refine seq_untrapped (n + 2) _ ?_ (.list [.atom "division_by_zero"]) _ _ _ ?body
      (sort_one "division_by_zero") ?k
    case body =>
      intro env E hE henv
      simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-division_by_zero:ensures/2-fun-0-/0».call,
        «-division_by_zero:ensures/2-fun-0-/2», «zero/1», decimal_tuple, Lynx.Except.pure_eq_ok,
        Result.ofExcept_ok, rok_bind]
      rw [«div/2».eq_def]
      dsimp only [Dispatcher.step]
      dl_maps
      have q1 : Erlang.erlang.«==/2» (.integer (-1)) (.integer 1) = .ok Term.false := rfl
      have q2 : Erlang.erlang.«==/2» (.integer 1) (.integer 1) = .ok Term.true := rfl
      try simp only [Term.atom.injEq, String.reduceEq, List.cons.injEq, reduceCtorEq, imp_self, false_and, and_false,
        forall_const, and_true, true_and, q1, q2, Result.ofExcept_ok, Term.false, Term.true, rguard_false,
        rguard_true, Term.integer.injEq, Int.natCast_eq_zero, hc, rok_bind]
      rw [ofTable_succ]
      dsimp only [Dispatcher.step]
      refine signal_leaves _ hE _ _ _ env henv _ ?_
      rfl
    case k => rfl

theorem div_int_by_zero (x e : Term)
    (requires : «div_int_by_zero:requires/2» x e = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_int_by_zero:ensures/2» Erlang.program.fun_table depth x e) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«div_int_by_zero:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨fx, hc⟩, he⟩ := requires
  obtain ⟨s, c, e0, hs, rfl⟩ := finite_spec fx
  obtain ⟨i, rfl⟩ := is_integer_spec he
  simp [Erlang.erlang.«element/2», cmp_ne, boolT] at hc
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «div_int_by_zero:ensures/2», pure_bind]
  rcases hs with rfl | rfl
  all_goals
    refine seq_untrapped (n + 2) _ ?_ (.list [.atom "division_by_zero"]) _ _ _ ?body
      (sort_one "division_by_zero") ?k
    case body =>
      intro env E hE henv
      simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-div_int_by_zero:ensures/2-fun-0-/0».call,
        «-div_int_by_zero:ensures/2-fun-0-/2», «zero/1», decimal_tuple, Lynx.Except.pure_eq_ok,
        Result.ofExcept_ok, rok_bind]
      rw [«div_int/2».eq_def]
      dsimp only [Dispatcher.step]
      dl_maps
      have q1 : Erlang.erlang.«==/2» (.integer (-1)) (.integer 1) = .ok Term.false := rfl
      have q2 : Erlang.erlang.«==/2» (.integer 1) (.integer 1) = .ok Term.true := rfl
      try simp only [Term.atom.injEq, String.reduceEq, List.cons.injEq, reduceCtorEq, imp_self, false_and, and_false,
        forall_const, and_true, true_and, q1, q2, Result.ofExcept_ok, Term.false, Term.true, rguard_false,
        rguard_true, Term.integer.injEq, Int.natCast_eq_zero, hc, rok_bind]
      rw [ofTable_succ]
      dsimp only [Dispatcher.step]
      refine signal_leaves _ hE _ _ _ env henv _ ?_
      rfl
    case k => rfl

theorem invalid_zero_by_zero (e1 e2 : Term)
    (requires : «invalid_zero_by_zero:requires/2» e1 e2 = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «invalid_zero_by_zero:ensures/2» Erlang.program.fun_table depth e1 e2) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«invalid_zero_by_zero:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨h1, h2⟩ := requires
  obtain ⟨i1, rfl⟩ := is_integer_spec h1
  obtain ⟨i2, rfl⟩ := is_integer_spec h2
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «invalid_zero_by_zero:ensures/2», pure_bind]
  refine seq_untrapped (n + 2) _ ?_ (.list [.atom "invalid_operation"]) _ _ _ ?body
    (sort_one "invalid_operation") ?k
  case body =>
    intro env E hE henv
    simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-invalid_zero_by_zero:ensures/2-fun-0-/0».call,
      «-invalid_zero_by_zero:ensures/2-fun-0-/2», «zero/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok, rok_bind]
    rw [«div/2».eq_def]
    dsimp only [Dispatcher.step]
    dl_maps
    try simp only [Term.atom.injEq, String.reduceEq, List.cons.injEq, reduceCtorEq, imp_self, false_and, and_false,
      forall_const, and_true, true_and, Result.ofExcept_ok, Term.false, Term.true, rguard_false,
      rguard_true, rok_bind]
    rw [ofTable_succ]
    dsimp only [Dispatcher.step]
    refine signal_leaves _ hE _ _ _ env henv _ ?_
    rfl
  case k => rfl

theorem invalid_round_infinity (s n mode : Term)
    (requires : «invalid_round_infinity:requires/3» s n mode = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «invalid_round_infinity:ensures/3» Erlang.program.fun_table depth s n mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«invalid_round_infinity:requires/3», Term.true, Lynx.Except.andAlso_eq_true, Except.ok.injEq]
    at requires
  have hs := sign_spec requires.1.1
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, depth = k + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «invalid_round_infinity:ensures/3», pure_bind]
  rcases hs with rfl | rfl
  all_goals
    refine seq_untrapped (k + 2) _ ?_ (.list [.atom "invalid_operation"]) _ _ _ ?body
      (sort_one "invalid_operation") ?k
    case body =>
      intro env E hE henv
      simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-invalid_round_infinity:ensures/3-fun-0-/0».call,
        «-invalid_round_infinity:ensures/3-fun-0-/3», «infinity/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok,
        rok_bind]
      rw [«round/3».eq_def]
      dsimp only [Dispatcher.step]
      dl_maps
      try simp only [Term.atom.injEq, String.reduceEq, List.cons.injEq, reduceCtorEq, imp_self, false_and, and_false,
        forall_const, and_true, true_and, Result.ofExcept_ok, Term.false, Term.true, rguard_false,
        rguard_true, rok_bind]
      rw [ofTable_succ]
      dsimp only [Dispatcher.step]
      refine signal_leaves _ hE _ _ _ env henv _ ?_
      rfl
    case k => rfl

theorem invalid_zero_times_infinity (s e : Term)
    (requires : «invalid_zero_times_infinity:requires/2» s e = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «invalid_zero_times_infinity:ensures/2» Erlang.program.fun_table depth s e) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«invalid_zero_times_infinity:requires/2», Term.true, Lynx.Except.andAlso_eq_true, Except.ok.injEq]
    at requires
  have hs := sign_spec requires.1
  obtain ⟨i, rfl⟩ := is_integer_spec requires.2
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «invalid_zero_times_infinity:ensures/2», pure_bind]
  suffices h : ∃ env', Reach {} _ Term.true env' by
    obtain ⟨env', h⟩ := h
    exact seq_reach h
  rcases hs with rfl | rfl
  all_goals
    refine untrapped_then {} (n + 2) _ ?_ (.list [.atom "invalid_operation"]) _ _ _ ?body1
      (sort_one "invalid_operation") ?k1
    case body1 =>
      intro env E hE henv
      simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-invalid_zero_times_infinity:ensures/2-fun-0-/0».call,
        «-invalid_zero_times_infinity:ensures/2-fun-0-/2», «infinity/1», «zero/1», Lynx.Except.pure_eq_ok,
        Result.ofExcept_ok, rok_bind]
      rw [«mult/2».eq_def]
      dsimp only [Dispatcher.step]
      dl_maps
      try simp only [Term.atom.injEq, String.reduceEq, List.cons.injEq, reduceCtorEq, imp_self, false_and, and_false,
        forall_const, and_true, true_and, Result.ofExcept_ok, Term.false, Term.true, rguard_false,
        rguard_true, rok_bind]
      rw [ofTable_succ]
      dsimp only [Dispatcher.step]
      refine signal_leaves _ hE _ _ _ env henv _ ?_
      rfl
    case k1 =>
      intro env
      simp only [«nan/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok, rok_bind, Result.andAlso_eq]
      refine reach_bind_ex (reach_ofExcept env _ Term.true ?_) ?_
      · rfl
      simp only [Term.true]
      refine untrapped_then env (n + 2) _ ?_ (.list [.atom "invalid_operation"]) _ _ _ ?body2
        (sort_one "invalid_operation") ?k2
      case body2 =>
        intro env E hE henv
        simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-invalid_zero_times_infinity:ensures/2-fun-1-/0».call,
          «-invalid_zero_times_infinity:ensures/2-fun-1-/2», «infinity/1», «zero/1», Lynx.Except.pure_eq_ok,
          Result.ofExcept_ok, rok_bind]
        rw [«mult/2».eq_def]
        dsimp only [Dispatcher.step]
        dl_maps
        try simp only [Term.atom.injEq, String.reduceEq, List.cons.injEq, reduceCtorEq, imp_self, false_and, and_false,
          forall_const, and_true, true_and, Result.ofExcept_ok, Term.false, Term.true, rguard_false,
          rguard_true, rok_bind]
        rw [ofTable_succ]
        dsimp only [Dispatcher.step]
        refine signal_leaves _ hE _ _ _ env henv _ ?_
        rfl
      case k2 =>
        intro env
        try simp only [«nan/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok, rok_bind]
        exact ⟨env, reach_ofExcept env _ Term.true (by rfl)⟩

end DecimalLaws
