module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import Elixir.Decimal.RangeLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Finite
public import DecimalLaws.RangeCtxFit
public import DecimalLaws.RangeFit
public import DecimalLaws.RangeAddStands
public import DecimalLaws.RangeFitIn

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`add/2` and `mult/2` of two finite decimals under a context with a precision of
at least 1, any rounding mode, emax at least 0, emin at most 0 and no traps
return the General Decimal Arithmetic result of their exact sum or product and
leave its flags, as `fit_in/2` states them (`add_in_any_context`,
`mult_in_any_context`), and under the default context as `fit/1` states them
(`add_in_context`, `mult_in_context`). `in_any_context/2` and `in_context/1` run
the operation under `Context.with/2` and sort the flags it leaves
(`in_any_context_reach`, `in_context_reach`); both operations pass `context/4`
an operand that stands for the exact result (`addMP_stands`, and the product
itself), which `context/4` rounds to `fit_in/2` of it (`ctx4_fit`,
`fit_in_spec`), the default context's `fit/1` being its instance there
(`fitV_eq`, `fitF_eq`, `fit_spec`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.RangeLawsTest

/-- The context map `in_context/1` runs its function under. -/
abbrev inE : List (Term × Term) :=
  [(.atom "__struct__", .atom "Elixir.Decimal.Context"), (.atom "emax", .integer 6144),
    (.atom "emin", .integer (-6143)), (.atom "flags", .nil), (.atom "precision", .integer 34),
    (.atom "rounding", .atom "half_up"),
    (.atom "traps", .list [.atom "invalid_operation", .atom "division_by_zero"])]

theorem inE_ok : CtxOk inE 34 .half_up (atoms []) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The traps of the default context. -/
abbrev dTL : List String := ["invalid_operation", "division_by_zero"]

/-- `in_context/1` returns what its function returns, paired with the flags it
leaves, sorted. -/
theorem in_context_reach (n : Nat) (f v : Term) (FL : List String)
    (hbody : ∀ env, ctxVal env = .map inE → ∃ env1 E1 G,
      Reach env ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) v env1 ∧ ctxVal env1 = .map E1 ∧
        CtxR E1 34 .half_up 6144 (-6143) dTL (atoms G) ∧ Erlang.lists.«sort/1» (atoms G) = .ok (atoms FL)) :
    ∃ env', Reach {} («in_context/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f)
      (.tuple #[v, atoms FL]) env' := by
  simp only [«in_context/1», pure_bind]
  apply with_reach_r {} _ inE_ok.r (by omega) (by omega) _ rfl
  intro env henv
  obtain ⟨env1, E1, G, h1, he1, hE1, hs⟩ := hbody env henv
  refine ⟨env1, ?_⟩
  simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-in_context/1-fun-0-/0».call, «-in_context/1-fun-0-/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  have hk : Term.getMapKeys [.atom "flags"] (.map E1) = [atoms G] := gmk (by simp [List.mapM_cons, hE1.flags])
  simp only [rok_bind, hk, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

theorem add_in_context (x y : Term) (requires : «add_in_context:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_in_context:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_in_context:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨fx, fy⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «add_in_context:ensures/2», pure_bind]
  have hbody : ∀ env, ctxVal env = .map inE → ∃ env1 E1 G,
      Reach env ((Dispatcher.ofTable Erlang.program.fun_table (n + 2)).call
        (.function false "Elixir.Decimal.RangeLawsTest" "-add_in_context:ensures/2-fun-0-" 0
          #[.tuple #[.integer s1, .integer c1, .integer e1], .tuple #[.integer s2, .integer c2, .integer e2]]) #[])
        (fitV (addS s1 s2 (exactXP s1 c1 e1 s2 c2 e2)) (exactXP s1 c1 e1 s2 c2 e2).natAbs (min e1 e2)) env1 ∧
      ctxVal env1 = .map E1 ∧ CtxR E1 34 .half_up 6144 (-6143) dTL (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitF (addS s1 s2 (exactXP s1 c1 e1 s2 c2 e2))
        (exactXP s1 c1 e1 s2 c2 e2).natAbs (min e1 e2))) := by
    intro env henv
    simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-add_in_context:ensures/2-fun-0-/0».call,
      «-add_in_context:ensures/2-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    obtain ⟨env2, h2, E1, G, he1, hE1, hs⟩ := add_reach (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
      (Dispatcher.ofTable Erlang.program.fun_table n) (ofTable_inner _ n) inE_ok.r.add s1 c1 e1 s2 c2 e2 _ env henv
      (fun env' => ∃ E1 G, ctxVal env' = .map E1 ∧ CtxR E1 34 .half_up 6144 (-6143) dTL (atoms G) ∧
        Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitF (addS s1 s2 (exactXP s1 c1 e1 s2 c2 e2))
          (exactXP s1 c1 e1 s2 c2 e2).natAbs (min e1 e2))))
      (by
        obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit (Dispatcher.ofTable Erlang.program.fun_table n)
          inE_ok.r (by omega) (by omega) _ _ _ _
          (by have := addMP_stands 34 .half_up s1 c1 e1 s2 c2 e2 hs1 hs2; rwa [addSignP_half] at this) env henv
        rw [← fitV_eq] at hr
        rw [← fitF_eq] at hs
        exact ⟨env', hr, E', G, he', hE', hs⟩)
    exact ⟨env2, E1, G, h2, he1, hE1, hs⟩
  obtain ⟨env', hin⟩ := in_context_reach (n + 2) _ _ _ hbody
  refine seq_reach (env' := env') (Reach.bind hin ?_)
  simp only [add_expected_spec s1 c1 e1 s2 c2 e2 hs1 hs2, fit_spec, Result.ofExcept_ok, rok_bind,
    Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

theorem mult_code_range (n : Nat) (s1 e1 s2 e2 : Int) (c1 c2 : Nat) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n)
        (dec (if s1 = s2 then 1 else -1) (c1 * c2 : Nat) (e1 + e2)) := by
  rw [ofTable_succ, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Result.pure_eq_ok, Int.natCast_mul]
  by_cases h : s1 = s2 <;> simp only [h, ↓reduceIte, Term.«true», Term.«false», rok_bind]

theorem mult_in_context (x y : Term) (requires : «mult_in_context:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_in_context:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_in_context:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨fx, fy⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  have hsign : s1 * s2 = if s1 = s2 then 1 else -1 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «mult_in_context:ensures/2», pure_bind]
  have hbody : ∀ env, ctxVal env = .map inE → ∃ env1 E1 G,
      Reach env ((Dispatcher.ofTable Erlang.program.fun_table (n + 2)).call
        (.function false "Elixir.Decimal.RangeLawsTest" "-mult_in_context:ensures/2-fun-0-" 0
          #[.tuple #[.integer s1, .integer c1, .integer e1], .tuple #[.integer s2, .integer c2, .integer e2]]) #[])
        (fitV (s1 * s2) (c1 * c2) (e1 + e2)) env1 ∧
      ctxVal env1 = .map E1 ∧ CtxR E1 34 .half_up 6144 (-6143) dTL (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitF (s1 * s2) (c1 * c2) (e1 + e2))) := by
    intro env henv
    simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-mult_in_context:ensures/2-fun-0-/0».call,
      «-mult_in_context:ensures/2-fun-0-/2», decimal_tuple, ofExcept_ok_bind, mult_code_range, «context/1»,
      «context/2», «context/3», ← hsign]
    rw [ctx_get_bind]
    obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit (Dispatcher.ofTable Erlang.program.fun_table n)
      inE_ok.r (by omega) (by omega) (s1 * s2, c1 * c2, e1 + e2, false) _ _ _ (stands_exact _ _ _ _) env henv
    rw [← fitV_eq] at hr
    rw [← fitF_eq] at hs
    refine ⟨env', E', G, Reach.get ?_, he', hE', hs⟩
    rw [henv]
    exact hr
  obtain ⟨env', hin⟩ := in_context_reach (n + 2) _ _ _ hbody
  refine seq_reach (env' := env') (Reach.bind hin ?_)
  have hm : «mult_expected/2» (.tuple #[.integer s1, .integer c1, .integer e1])
      (.tuple #[.integer s2, .integer c2, .integer e2]) =
        «fit/1» (.tuple #[.integer (s1 * s2), .integer (c1 * c2 : Nat), .integer (e1 + e2)]) := by
    simp [«mult_expected/2»]
  simp only [hm, fit_spec, Result.ofExcept_ok, rok_bind, Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

/-- The context map `in_any_context/2` runs its function under. -/
abbrev anyE (P : Nat) (m : Mode) (emax emin : Int) : List (Term × Term) :=
  [(.atom "__struct__", .atom "Elixir.Decimal.Context"), (.atom "flags", .nil), (.atom "precision", .integer P),
    (.atom "rounding", .atom m.name), (.atom "emax", .integer emax), (.atom "emin", .integer emin),
    (.atom "traps", .nil)]

theorem anyE_ok (P : Nat) (m : Mode) (emax emin : Int) : CtxR (anyE P m emax emin) P m emax emin [] (atoms []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => by simp at h⟩

/-- `in_any_context/2` returns what its function returns, paired with the flags
it leaves, sorted. -/
theorem in_any_context_reach (n P : Nat) (m : Mode) (emax emin : Int) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (f v : Term) (FL : List String)
    (hbody : ∀ env, ctxVal env = .map (anyE P m emax emin) → ∃ env1 E1 G,
      Reach env ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) v env1 ∧ ctxVal env1 = .map E1 ∧
        CtxR E1 P m emax emin [] (atoms G) ∧ Erlang.lists.«sort/1» (atoms G) = .ok (atoms FL)) :
    ∃ env', Reach {} («in_any_context/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
      (.tuple #[.integer P, .atom m.name, .integer emax, .integer emin]) f) (.tuple #[v, atoms FL]) env' := by
  simp only [«in_any_context/2», pure_bind]
  apply with_reach_r {} _ (anyE_ok P m emax emin) hP hle _ rfl
  intro env henv
  obtain ⟨env1, E1, G, h1, he1, hE1, hs⟩ := hbody env henv
  refine ⟨env1, ?_⟩
  simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-in_any_context/2-fun-0-/0».call,
    «-in_any_context/2-fun-0-/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  have hk : Term.getMapKeys [.atom "flags"] (.map E1) = [atoms G] := gmk (by simp [List.mapM_cons, hE1.flags])
  simp only [rok_bind, hk, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

theorem add_in_any_context (x y ctx : Term)
    (requires : «add_in_any_context:requires/3» x y ctx = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_in_any_context:ensures/3» Erlang.program.fun_table depth x y ctx) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_in_any_context:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨fx, fy⟩, hc⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  obtain ⟨P, m, emax, emin, hP, hmin, hmax, rfl⟩ := context_spec hc
  have hle : emin ≤ emax := by omega
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «add_in_any_context:ensures/3», pure_bind]
  have hbody : ∀ env, ctxVal env = .map (anyE P m emax emin) → ∃ env1 E1 G,
      Reach env ((Dispatcher.ofTable Erlang.program.fun_table (n + 2)).call
        (.function false "Elixir.Decimal.RangeLawsTest" "-add_in_any_context:ensures/3-fun-0-" 0
          #[.tuple #[.integer s1, .integer c1, .integer e1], .tuple #[.integer s2, .integer c2, .integer e2]]) #[])
        (fitVA P m emax emin (addSignP m s1 s2 (exactXP s1 c1 e1 s2 c2 e2)) (exactXP s1 c1 e1 s2 c2 e2).natAbs
          (min e1 e2)) env1 ∧
      ctxVal env1 = .map E1 ∧ CtxR E1 P m emax emin [] (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitFA P m emax emin (addSignP m s1 s2 (exactXP s1 c1 e1 s2 c2 e2))
        (exactXP s1 c1 e1 s2 c2 e2).natAbs (min e1 e2))) := by
    intro env henv
    simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-add_in_any_context:ensures/3-fun-0-/0».call,
      «-add_in_any_context:ensures/3-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    obtain ⟨env2, h2, E1, G, he1, hE1, hs⟩ := add_reach (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
      (Dispatcher.ofTable Erlang.program.fun_table n) (ofTable_inner _ n) (anyE_ok P m emax emin).add
      s1 c1 e1 s2 c2 e2 _ env henv
      (fun env' => ∃ E1 G, ctxVal env' = .map E1 ∧ CtxR E1 P m emax emin [] (atoms G) ∧
        Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitFA P m emax emin
          (addSignP m s1 s2 (exactXP s1 c1 e1 s2 c2 e2)) (exactXP s1 c1 e1 s2 c2 e2).natAbs (min e1 e2))))
      (by
        obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit (Dispatcher.ofTable Erlang.program.fun_table n)
          (anyE_ok P m emax emin) hP hle _ _ _ _ (addMP_stands P m s1 c1 e1 s2 c2 e2 hs1 hs2) env henv
        exact ⟨env', hr, E', G, he', hE', hs⟩)
    exact ⟨env2, E1, G, h2, he1, hE1, hs⟩
  obtain ⟨env', hin⟩ := in_any_context_reach (n + 2) P m emax emin hP hle _ _ _ hbody
  refine seq_reach (env' := env') (Reach.bind hin ?_)
  simp only [add_expected_in_spec s1 c1 e1 s2 c2 e2 hs1 hs2, fit_in_spec _ _ _ _ _ _ _ hP, Result.ofExcept_ok,
    rok_bind, Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

theorem mult_in_any_context (x y ctx : Term)
    (requires : «mult_in_any_context:requires/3» x y ctx = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_in_any_context:ensures/3» Erlang.program.fun_table depth x y ctx) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_in_any_context:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨fx, fy⟩, hc⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  obtain ⟨P, m, emax, emin, hP, hmin, hmax, rfl⟩ := context_spec hc
  have hle : emin ≤ emax := by omega
  have hsign : s1 * s2 = if s1 = s2 then 1 else -1 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «mult_in_any_context:ensures/3», pure_bind]
  have hbody : ∀ env, ctxVal env = .map (anyE P m emax emin) → ∃ env1 E1 G,
      Reach env ((Dispatcher.ofTable Erlang.program.fun_table (n + 2)).call
        (.function false "Elixir.Decimal.RangeLawsTest" "-mult_in_any_context:ensures/3-fun-0-" 0
          #[.tuple #[.integer s1, .integer c1, .integer e1], .tuple #[.integer s2, .integer c2, .integer e2]]) #[])
        (fitVA P m emax emin (s1 * s2) (c1 * c2) (e1 + e2)) env1 ∧
      ctxVal env1 = .map E1 ∧ CtxR E1 P m emax emin [] (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitFA P m emax emin (s1 * s2) (c1 * c2) (e1 + e2))) := by
    intro env henv
    simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-mult_in_any_context:ensures/3-fun-0-/0».call,
      «-mult_in_any_context:ensures/3-fun-0-/2», decimal_tuple, ofExcept_ok_bind, mult_code_range, «context/1»,
      «context/2», «context/3», ← hsign]
    rw [ctx_get_bind]
    obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit (Dispatcher.ofTable Erlang.program.fun_table n)
      (anyE_ok P m emax emin) hP hle (s1 * s2, c1 * c2, e1 + e2, false) _ _ _ (stands_exact _ _ _ _) env henv
    refine ⟨env', E', G, Reach.get ?_, he', hE', hs⟩
    rw [henv]
    exact hr
  obtain ⟨env', hin⟩ := in_any_context_reach (n + 2) P m emax emin hP hle _ _ _ hbody
  refine seq_reach (env' := env') (Reach.bind hin ?_)
  simp only [mult_expected_in_spec, fit_in_spec _ _ _ _ _ _ _ hP, Result.ofExcept_ok, rok_bind,
    Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

end DecimalLaws
