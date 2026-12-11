module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SignalsLawsTest
public import Erlang.program
public import DecimalLaws.Finite
public import DecimalLaws.AnyCtx5
public import DecimalLaws.SigMult
public import DecimalLaws.SigWith

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The default context, from a fresh process, divides a finite decimal by an
infinity to a zero at etiny, `emin - precision + 1`, and records Clamped as its
only flag (`div_by_infinity`): `div/2` reads emin from the context, builds the
zero at etiny and calls `context/4` on it with the Clamped signal, which
returns the zero as is and records the signal (`ctx4_clamped`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SignalsLawsTest

theorem result_flags_reach (D : Dispatcher) (f : Term) (env : Environment) (v : Term) (F : List String)
    (hbody : ∃ env1 E1, Reach env (D.call f #[]) v env1 ∧ ctxVal env1 = .map E1 ∧
      CtxOk E1 34 .half_up (atoms F))
    (hs : Erlang.lists.«sort/1» (atoms F) = .ok (atoms F)) :
    ∃ env', Reach env («result_flags/1» D f) (.tuple #[v, atoms F]) env' := by
  obtain ⟨env1, E1, h1, he1, hE1⟩ := hbody
  refine ⟨env1, ?_⟩
  simp only [«result_flags/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  have hk : Term.getMapKeys [.atom "flags"] (.map E1) = [atoms F] := gmk (by simp [List.mapM_cons, hE1.flags])
  simp only [rok_bind, hk, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

/-- `context/4` returns a zero at etiny as is and records the Clamped signal
in a context without flags. -/
theorem ctx4_clamped (D : Dispatcher) {E : List (Term × Term)} (h : CtxOk E 34 .half_up (atoms [])) (s : Int)
    (env : Environment) :
    Reach env («context/4» D (dec s 0 (-6176)) (atoms ["clamped"]) (boolT false) (.map E)) (dec s 0 (-6176))
      { env with pdict := (Term.mapPut ctxKey
        (.map (Term.mapPut (.atom "flags") (atoms (recF ["clamped"] [])) E)) env.pdict) } := by
  simp only [«context/4», ck_struct h, «context/5», boolT_false, dec_keys_coef, Term.atom.injEq, String.reduceEq,
    imp_self, reduceCtorEq, false_and, and_false, forall_const,
    exponent_limits_zero_any h s (-6176) _ _ _ (by omega) (by omega), ofExcept_ok_bind]
  have hm : «merge_signals/3» (atoms ["clamped"]) Term.nil Term.nil = .ok (atoms ["clamped"]) := by
    simp [«merge_signals/3»]
  simp only [hm, ofExcept_ok_bind]
  exact Reach.bind (handle_error_flags D h (by omega) "clamped" [] (by simp [okSigs, okSig]) _ env) (Reach.ok _ _)

theorem div_by_infinity (x s : Term) (requires : «div_by_infinity:requires/2» x s = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_by_infinity:ensures/2» Erlang.program.fun_table depth x s) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«div_by_infinity:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨fx, hs⟩ := requires
  obtain ⟨s1, c, e, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, rfl, hs2⟩ : ∃ s2 : Int, s = .integer s2 ∧ (s2 = 1 ∨ s2 = -1) := by
    rcases sign_spec (by simpa using hs) with rfl | rfl
    · exact ⟨1, rfl, Or.inl rfl⟩
    · exact ⟨-1, rfl, Or.inr rfl⟩
  have hsign : (if s1 = s2 then (1 : Int) else -1) = s1 * s2 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «div_by_infinity:ensures/2», pure_bind]
  have hbody : ∃ env1 E1, Reach {} ((Dispatcher.ofTable Erlang.program.fun_table (n + 2)).call
      (.function false "Elixir.Decimal.SignalsLawsTest" "-div_by_infinity:ensures/2-fun-0-" 0
        #[.tuple #[.integer s1, .integer c, .integer e], .integer s2]) #[])
      (dec (s1 * s2) 0 (-6176)) env1 ∧ ctxVal env1 = .map E1 ∧ CtxOk E1 34 .half_up (atoms ["clamped"]) := by
    simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-div_by_infinity:ensures/2-fun-0-/0».call,
      «-div_by_infinity:ensures/2-fun-0-/2», «infinity/1», decimal_tuple, Lynx.Except.pure_eq_ok,
      Result.ofExcept_ok, rok_bind]
    rw [ofTable_succ, «div/2».eq_def]
    dsimp only [Dispatcher.step]
    dl_maps
    simp only [Term.atom.injEq, String.reduceEq, List.cons.injEq, reduceCtorEq, imp_self, false_and, and_false,
      forall_const, and_true, true_and]
    rw [← hsign]
    by_cases q : s1 = s2 <;>
      simp only [q, cmp_eq, decide_true, decide_false, boolT_true, boolT_false, ↓reduceIte, Term.true, Term.false,
        Result.ofExcept_ok, rok_bind, Result.pure_eq_ok]
    all_goals
      rw [ctx_get_bind]
      refine ⟨_, _, Reach.get ?_, ctxVal_put_ok {} _, defE_ok.put _⟩
      rw [ctxVal_empty]
      have kr := ck_emin defE_ok
      revert kr
      dl_maps
      intro kr
      have e6 : (-6143 - ((34 : Nat) : Int) + 1) = -6176 := by omega
      simp only [kr, etiny_any defE_ok, e6, Result.ofExcept_ok, rok_bind, Result.pure_eq_ok]
      exact ctx4_clamped _ defE_ok _ {}
  obtain ⟨env1, E1, h1, he1, hE1⟩ := hbody
  obtain ⟨env', hf⟩ := result_flags_reach _ _ {} _ ["clamped"] ⟨env1, E1, h1, he1, hE1⟩ (sort_one "clamped")
  refine seq_reach (env' := env') (Reach.bind hf ?_)
  have hel : Erlang.erlang.«element/2» (.integer 1) (.tuple #[.integer s1, .integer c, .integer e]) =
      .ok (.integer s1) := by simp [Erlang.erlang.«element/2»]
  have hl : atoms ["clamped"] = Term.list [.atom "clamped"] := rfl
  simp only [hel, Erlang.erlang.«*/2_integers», decimal_tuple, Result.ofExcept_ok, rok_bind, hl,
    Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

end DecimalLaws
