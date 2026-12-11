module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import DecimalLaws.AnyCtx
public import DecimalLaws.Ctx5

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`Context.with/2` from a fresh process puts the context in the process
dictionary, runs the function with it there and returns what the function
returns (`with_reach`).
-/

namespace DecimalLaws

theorem ctxVal_put (env : Environment) (C : Term) (hC : C ≠ .atom "undefined") :
    ctxVal { env with pdict := Term.mapPut ctxKey C env.pdict } = C := by
  simp only [ctxVal, lookupCtx]
  rw [lookup_mapPut]
  simp only [Option.getD_some]

theorem with_reach (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} (h : CtxOk E P m .nil)
    (hP : 1 ≤ P) (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = .map E → ∃ env', Reach env (D.call f #[]) v env') :
    ∃ env', Reach {} (Elixir.Decimal.Context.«with/2» D (.map E) f) v env' := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) {}
  obtain ⟨env2, h2⟩ := hbody _ (ctxVal_put {} (.map E) (by simp))
  simp only [Elixir.Decimal.Context.«with/2», ck_struct h, hf, Result.ofExcept_ok, Term.true, rguard_true,
    validate_any h hP, rok_bind]
  have after : ∀ (t X : Term) (env : Environment), ∃ env', Reach env
      ((Result.ok t).guard (fun _ => pure X) (fun _ => pure w) >>= fun _8 =>
        Elixir.Process.«put/2» D (Term.atom "$decimal_context") _8 >>= fun _ => pure v) v env' := by
    intro t X env
    simp only [Result.guard_eq, Result.tryWith_ok]
    split
    · obtain ⟨u, hu⟩ := put_reach D ctxKey X env
      exact ⟨_, Reach.bind (Reach.ok _ _) (Reach.bind hu (Reach.ok _ _))⟩
    · obtain ⟨u, hu⟩ := put_reach D ctxKey w env
      exact ⟨_, Reach.bind (Reach.ok _ _) (Reach.bind hu (Reach.ok _ _))⟩
  obtain ⟨env3, h3⟩ := after (w.isMember [Term.atom "false", Term.atom "nil"]) _ env2
  exact ⟨env3, Reach.bind hw (Reach.tryWith h2 h3)⟩

end DecimalLaws
