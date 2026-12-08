module

public import Lynx

@[expose] public section

open Lynx

/-!
A computation that only reads and replaces its environment, run from an
environment, returns a value and leaves an environment (`Reach`). Binding,
catching exceptions with `Result.tryWith` and running it behave as running the
value's continuation from the environment it leaves.
-/

namespace DecimalLaws

/-- From `env`, the computation reads and replaces the environment until it
returns `v`, leaving `env'`. -/
inductive Reach {α : Type} : Environment → Result α → α → Environment → Prop
  | ok (env : Environment) (v : α) : Reach env (.ok v) v env
  | get {env : Environment} {f : Environment → Result α} {v : α} {env' : Environment} :
      Reach env (f env) v env' → Reach env (.get f) v env'
  | set {env e : Environment} {r : Result α} {v : α} {env' : Environment} :
      Reach e r v env' → Reach env (.set e r) v env'

theorem Reach.run_bind {α β : Type} {env : Environment} {r : Result α} {v : α} {env' : Environment}
    (h : Reach env r v env') (k : α → Result β) (c : List ScheduleChoice) :
    (r >>= k).run env c = (k v).run env' c := by
  induction h with
  | ok => rfl
  | get _ ih =>
    show (Result.get fun e => _ >>= k).run _ c = _
    rw [Result.get_continuation_apply]
    exact ih
  | set _ ih =>
    show (Result.set _ (_ >>= k)).run _ c = _
    rw [Result.set_continuation_apply]
    exact ih

theorem Reach.bind {α β : Type} {env env1 env2 : Environment} {r : Result α} {v : α} {f : α → Result β}
    {w : β} (h : Reach env r v env1) (hf : Reach env1 (f v) w env2) : Reach env (r >>= f) w env2 := by
  induction h with
  | ok => exact hf
  | get _ ih => exact Reach.get (ih hf)
  | set _ ih => exact Reach.set (ih hf)

theorem Reach.handle_bind {α β : Type} {env env1 env2 : Environment} {r : Result α} {v : α}
    {g : α → Result β} {h : Exception → Result β} {w : β} (hr : Reach env r v env1)
    (hg : Reach env1 (Result.handle (g v) h) w env2) :
    Reach env (Result.handle (Result.bind r g) h) w env2 := by
  induction hr with
  | ok => exact hg
  | get _ ih => exact Reach.get (ih hg)
  | set _ ih => exact Reach.set (ih hg)

theorem Reach.tryWith {α β : Type} {env env1 env2 : Environment} {r : Result α} {v : α}
    {next : α → Result β} {handler : Exception → Result β} {w : β} (hr : Reach env r v env1)
    (hn : Reach env1 (next v) w env2) : Reach env (Result.tryWith r next handler) w env2 := by
  unfold Result.tryWith
  exact Reach.bind (Reach.handle_bind hr (Reach.ok _ _)) hn

theorem seq_reach {r : Result Term} {v : Term} {env' : Environment} (h : Reach {} r v env') :
    Lynx.sequential r = Lynx.Outcome.ok v := by
  unfold Lynx.sequential
  rw [← bind_pure r, h.run_bind]
  simp

end DecimalLaws
