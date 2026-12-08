module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SignalsLawsTest
public import Erlang.program
public import DecimalLaws.Finite
public import DecimalLaws.SigSpec

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The default context, from a fresh process, records in its flags what rounding
the exact product of two finite decimals drops (`mult_flags`): `mult/2` builds
the exact product and calls `context/1` on it, which rounds it as `context/4`
does (`ctx4_flags`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SignalsLawsTest

/-- The default context with no flags, as a map. -/
abbrev defE : List (Term × Term) := Term.mapPut (.atom "flags") .nil ctxEntries

theorem defE_ok : CtxOk defE 34 .half_up (atoms []) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ctxVal_empty : ctxVal {} = .map defE := by
  simp only [ctxVal, lookupCtx]
  rfl

theorem flags_after_reach (D : Dispatcher) (f : Term) (env : Environment) (F : List String)
    (hbody : ∃ v env1 E1, Reach env (D.call f #[]) v env1 ∧ ctxVal env1 = .map E1 ∧
      CtxOk E1 34 .half_up (atoms F))
    (hs : Erlang.lists.«sort/1» (atoms F) = .ok (atoms F)) :
    ∃ env', Reach env («flags_after/1» D f) (atoms F) env' := by
  obtain ⟨v, env1, E1, h1, he1, hE1⟩ := hbody
  refine ⟨env1, ?_⟩
  simp only [«flags_after/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  have hk : Term.getMapKeys [.atom "flags"] (.map E1) = [atoms F] := gmk (by simp [List.mapM_cons, hE1.flags])
  simp only [rok_bind, hk, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

theorem mult_codeS (n : Nat) (s1 e1 s2 e2 : Int) (c1 c2 : Nat) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n)
        (dec (if s1 = s2 then 1 else -1) (c1 * c2 : Nat) (e1 + e2)) := by
  rw [ofTable_succ, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Result.pure_eq_ok, Int.natCast_mul]
  by_cases h : s1 = s2 <;> simp only [h, ↓reduceIte, Term.«true», Term.«false», rok_bind]

theorem rndCtx_falseS (s : Int) (c : Nat) (e : Int) :
    rndCtx 34 .half_up s c e false = rndL 34 .half_up s c e := by
  unfold rndCtx
  by_cases h : 34 < ndig c
  · rw [ite_t h, rndC_eq 34 .half_up s c e (by omega) h]
  · rw [ite_f h]; unfold rndL; rw [ite_f h]

theorem mult_flags (x y : Term) (requires : «mult_flags:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_flags:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_flags:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨fx, fy⟩, hc1⟩, hc2⟩, hadj⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  simp [Erlang.erlang.«element/2», cmp_ne, boolT] at hc1 hc2
  have hprod : «product/2» (.tuple #[.integer s1, .integer c1, .integer e1])
      (.tuple #[.integer s2, .integer c2, .integer e2]) =
        .ok (.tuple #[.integer (s1 * s2), .integer (c1 * c2 : Nat), .integer (e1 + e2)]) := by
    simp [«product/2»]
  simp only [hprod, Lynx.Except.ok_bind, adjusted_spec, cmp_ge] at hadj
  have hadj' : -6143 ≤ e1 + e2 + ndig (c1 * c2) - 1 := by
    by_cases q : -6143 ≤ e1 + e2 + ndig (c1 * c2) - 1
    · exact q
    · simp [q, boolT] at hadj
  simp only [hprod, Lynx.Except.ok_bind, rounded_specS] at hn
  obtain ⟨s, c, e, hc, he, heq⟩ := normal_specS hn
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at heq
  obtain ⟨-, hcq, heq⟩ := heq
  have hsign : s1 * s2 = if s1 = s2 then 1 else -1 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  have n2 : (rndCtx 34 .half_up (s1 * s2) (c1 * c2) (e1 + e2) false).2.2 +
      ndig (rndCtx 34 .half_up (s1 * s2) (c1 * c2) (e1 + e2) false).2.1 - 1 ≤ 6144 := by
    rw [rndCtx_falseS]
    have h1 : (rndL 34 .half_up (s1 * s2) (c1 * c2) (e1 + e2)).2.1 = c := by exact_mod_cast hcq
    rw [h1, heq]
    have := ndig_le_of_lt c 34 (by omega) hc
    omega
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «mult_flags:ensures/2», pure_bind]
  have hbody : ∃ v env1 E1, Reach {} ((Dispatcher.ofTable Erlang.program.fun_table (n + 2)).call
      (.function false "Elixir.Decimal.SignalsLawsTest" "-mult_flags:ensures/2-fun-0-" 0
        #[.tuple #[.integer s1, .integer c1, .integer e1], .tuple #[.integer s2, .integer c2, .integer e2]]) #[])
      v env1 ∧ ctxVal env1 = .map E1 ∧ CtxOk E1 34 .half_up (atoms (flagsC (c1 * c2) false)) := by
    simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-mult_flags:ensures/2-fun-0-/0».call,
      «-mult_flags:ensures/2-fun-0-/2», decimal_tuple, ofExcept_ok_bind, mult_codeS, «context/1», «context/2»,
      «context/3», ← hsign]
    rw [ctx_get_bind]
    obtain ⟨v, env1, E1, h1, he1, hE1⟩ := ctx4_flags (Dispatcher.ofTable Erlang.program.fun_table n) defE_ok
      (s1 * s2) (c1 * c2) (e1 + e2) false (Nat.mul_ne_zero hc1 hc2) (fun h => by cases h)
      hadj' n2 {} ctxVal_empty
    refine ⟨v, env1, E1, Reach.get ?_, he1, hE1⟩
    rw [ctxVal_empty]
    exact h1
  obtain ⟨env', hf⟩ := flags_after_reach _ _ {} (flagsC (c1 * c2) false) hbody (sort_flags _ _)
  refine seq_reach (env' := env') (Reach.bind hf ?_)
  simp only [hprod, expected_spec, Result.ofExcept_ok, rok_bind, Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

end DecimalLaws
