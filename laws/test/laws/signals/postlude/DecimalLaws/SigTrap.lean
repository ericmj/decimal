module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import Elixir.Decimal.Error
public import Elixir.Decimal.SignalsLawsTest
public import Erlang.program
public import DecimalLaws.SigWith

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
A computation that raises an exception, run from an environment, leaves an
environment (`Raises`), and `Result.tryWith` hands the exception to its
handler. A trapped signal under the default context records the signal and
raises its `Decimal.Error` (`trap_raises`), as `compare_nan/1` does under a
context without traps (`compare_nan_raises_u`). `rescue_error/1` turns the
raised error into its signal, its reason and the flags, sorted
(`rescue_reach`), so `trapped/1` and `untrapped_raise/1` from a fresh process
return them (`trapped_reach`, `untrapped_raise_reach`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SignalsLawsTest

/-- The `Decimal.Error` struct with the given signal and reason. -/
def errT (a : String) (r : Term) : Term :=
  .map [(.atom "__exception__", .atom "true"), (.atom "__struct__", .atom "Elixir.Decimal.Error"),
    (.atom "reason", r), (.atom "signal", .atom a)]

theorem exception_ok (m : Nat) (a : String) (r : Term) :
    Elixir.Decimal.Error.«exception/1» (Dispatcher.ofTable Erlang.program.fun_table m)
      (.list [.tuple #[.atom "signal", .atom a], .tuple #[.atom "reason", r]]) = .ok (errT a r) := by
  simp only [Elixir.Decimal.Error.«exception/1», Elixir.Decimal.Error.«__struct__/1», Elixir.Enum.«reduce/3»,
    Erlang.erlang.«is_list/1», Result.ofExcept_ok, pure_bind]
  simp only [Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
    Erlang.program.«Elixir.Decimal.Error:-__struct__/1-fun-0-/2».call, Elixir.Decimal.Error.«-__struct__/1-fun-0-/2»,
    Term.true, rguard_true, Erlang.erlang.«is_map/1», guard_true, Result.ofExcept_ok, rok_bind]
  rfl

/-- From `env`, the computation reads and replaces the environment until it
raises `e`, leaving `env'`. -/
inductive Raises {α : Type} : Environment → Result α → Exception → Environment → Prop
  | error (env : Environment) (e : Exception) : Raises env (.error e) e env
  | get {env : Environment} {f : Environment → Result α} {e : Exception} {env' : Environment} :
      Raises env (f env) e env' → Raises env (.get f) e env'
  | set {env e0 : Environment} {r : Result α} {e : Exception} {env' : Environment} :
      Raises e0 r e env' → Raises env (.set e0 r) e env'

theorem Raises.bind {α β : Type} {env env1 : Environment} {r : Result α} {e : Exception}
    (h : Raises env r e env1) (f : α → Result β) : Raises env (r >>= f) e env1 := by
  induction h with
  | error => exact Raises.error _ _
  | get _ ih => exact Raises.get ih
  | set _ ih => exact Raises.set ih

theorem Reach.bind_raises {α β : Type} {env env1 env2 : Environment} {r : Result α} {v : α}
    {f : α → Result β} {e : Exception} (h : Reach env r v env1) (hf : Raises env1 (f v) e env2) :
    Raises env (r >>= f) e env2 := by
  induction h with
  | ok => exact hf
  | get _ ih => exact Raises.get (ih hf)
  | set _ ih => exact Raises.set (ih hf)

theorem Raises.tryWith {α β : Type} {env env1 env2 : Environment} {r : Result α} {e : Exception}
    {next : α → Result β} {handler : Exception → Result β} {w : β} (hr : Raises env r e env1)
    (he : e ≠ .exhausted) (hh : Reach env1 (handler e) w env2) :
    Reach env (Result.tryWith r next handler) w env2 := by
  unfold Result.tryWith
  refine Reach.bind (v := Except.error e) ?_ hh
  clear hh
  induction hr with
  | error env e =>
    cases e with
    | exhausted => exact absurd rfl he
    | _ => exact Reach.ok _ _
  | get _ ih => exact Reach.get (ih he)
  | set _ ih => exact Reach.set (ih he)

theorem rescue_reach (D : Dispatcher) (f : Term) {env env1 : Environment} {a : String} {r C F F' : Term}
    (hr : Raises env (D.call f #[]) (.error (errT a r)) env1)
    (hc : ctxVal env1 = C) (hf : Term.getMapKeys [.atom "flags"] C = [F])
    (hs : Erlang.lists.«sort/1» F = .ok F') :
    Reach env («rescue_error/1» D f) (.tuple #[.atom a, r, F']) env1 := by
  unfold «rescue_error/1»
  refine Raises.tryWith (Raises.bind hr _) (by nofun) ?_
  have g1 : Erlang.erlang.«map_get/2» (.atom "__struct__") (errT a r) = .ok (.atom "Elixir.Decimal.Error") :=
    id rfl
  have g2 : Erlang.erlang.«==/2» (.atom "Elixir.Decimal.Error") (.atom "Elixir.Decimal.Error") = .ok Term.true :=
    id rfl
  have g3 : Erlang.erlang.«is_map_key/2» (.atom "__exception__") (errT a r) = .ok Term.true := id rfl
  have g4 : Erlang.erlang.«=:=/2» Term.true (.atom "true") = .ok Term.true := id rfl
  have k1 : Term.getMapKeys [.atom "signal"] (errT a r) = [.atom a] := id rfl
  have k2 : Term.getMapKeys [.atom "reason"] (errT a r) = [r] := id rfl
  simp only [Exception.classTerm, Exception.reason, g1, g2, g3, g4, Result.ofExcept_ok, rok_bind,
    Result.andAlso_eq, Term.true, Result.tryWith_ok, rguard_true, k1, k2, pure_bind, bind_assoc]
  rw [ctx_get_bind]
  refine Reach.get ?_
  rw [hc]
  simp only [rok_bind, hf, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

/-- A trapped signal, one the default context traps. -/
def Trapped (a : String) : Prop := a = "invalid_operation" ∨ a = "division_by_zero"

theorem record_one_t {a : String} (ha : Trapped a) :
    «record_signals/4» (.list [.atom a]) .nil traps (.atom "nil") =
      .ok (.tuple #[.list [.atom a], .atom a]) := by
  have m0 : Erlang.lists.«member/2» (.atom a) Term.nil = .ok (.atom "false") := by
    rw [Erlang.lists.«member/2»]; rfl
  have m1 : Erlang.lists.«member/2» (.atom a) traps = .ok (.atom "true") := by
    rcases ha with rfl | rfl <;> (rw [Erlang.lists.«member/2»]; rfl)
  have e0 : Erlang.erlang.«==/2» (.atom "nil") (.atom "nil") = .ok (.atom "true") := rfl
  show «record_signals/4» (.cons (.atom a) .nil) .nil traps (.atom "nil") = _
  rw [«record_signals/4»]
  simp only [m0, m1, e0, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Lynx.Except.andAlso_true]
  rw [«record_signals/4»]
  rfl

theorem ctx_keys_flags1 (F : Term) : Term.getMapKeys [.atom "flags"] (ctxF F) = [F] := id rfl

theorem ctxF_ne_undefined (F : Term) : ctxF F ≠ .atom "undefined" := by
  simp [ctxF]

theorem ctx_set_reach_t (D : Dispatcher) (a : String) (env : Environment) :
    Reach env (Elixir.Decimal.Context.«set/1» D (ctxF (.list [.atom a]))) (.atom "ok")
      { env with pdict := Term.mapPut ctxKey (ctxF (.list [.atom a])) env.pdict } := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (ctxF (.list [.atom a])) env
  have hv : Elixir.Decimal.Context.«validate!/1» (ctxF (.list [.atom a])) = .ok (.atom "ok") := validate_ctx [a]
  simp only [Elixir.Decimal.Context.«set/1», ctx_keys_struct, hv, Result.ofExcept_ok, rok_bind]
  exact Reach.bind hw (Reach.ok _ _)

/-- A trapped signal under the default context without flags records the
signal and returns the error that the caller raises. -/
theorem trap_reach (D : Dispatcher) {a : String} (ha : Trapped a) (reason R : Term) (env : Environment)
    (henv : ctxVal env = ctxF .nil) :
    Reach env («handle_error/4» D (.atom a) reason R (.atom "nil"))
      (.tuple #[.atom "error", .list [.tuple #[.atom "signal", .atom a], .tuple #[.atom "reason", reason]]])
      { env with pdict := Term.mapPut ctxKey (ctxF (.list [.atom a])) env.pdict } := by
  have hl : Erlang.erlang.«is_list/1» (.atom a) = .ok Term.false := rfl
  simp only [«handle_error/4», hl, Result.ofExcept_ok, Term.false, rguard_false, «do_handle_error/4»,
    Term.isMember, atom_equalExact, String.reduceEq, decide_false, decide_true, Bool.false_eq_true,
    List.any_cons, List.any_nil, Bool.or_false, Bool.false_or, ite_true, ite_false, Result.guard_eq,
    Result.tryWith_ok, Term.atom.injEq, imp_self, reduceCtorEq, forall_const]
  rw [ctx_get_bind]
  refine Reach.get ?_
  rw [henv]
  have ne1 : Erlang.erlang.«=/=/2» (.list [.atom a]) .nil = .ok Term.true := ne_exact_cons_nil _ _
  simp only [rok_bind, ctx_keys_flags, record_one_t ha, Result.ofExcept_ok, ne1, Term.true,
    is_map_ctx, update_ctx, Result.tryWith_ok, bind_assoc]
  refine Reach.bind (ctx_set_reach_t D a env) ?_
  rcases ha with rfl | rfl <;> exact Reach.ok _ _

/-- A trapped signal under the default context without flags raises the
`Decimal.Error` of the signal and leaves the signal in the flags. -/
theorem trap_raises (m : Nat) {a : String} (ha : Trapped a) (reason R : Term) (env : Environment)
    (henv : ctxVal env = ctxF .nil) (k : Term → Result Term)
    (hk : k (.tuple #[.atom "error", .list [.tuple #[.atom "signal", .atom a], .tuple #[.atom "reason", reason]]]) =
      (Elixir.Decimal.Error.«exception/1» (Dispatcher.ofTable Erlang.program.fun_table m)
        (.list [.tuple #[.atom "signal", .atom a], .tuple #[.atom "reason", reason]]) >>= fun s =>
          .error (.error s))) :
    ∃ env1, Raises env («handle_error/4» (Dispatcher.ofTable Erlang.program.fun_table m) (.atom a) reason R
      (.atom "nil") >>= k) (.error (errT a reason)) env1 ∧ ctxVal env1 = ctxF (.list [.atom a]) := by
  refine ⟨_, Reach.bind_raises (trap_reach _ ha reason R env henv) ?_, ctxVal_put_u env _ (ctxF_ne_undefined _)⟩
  rw [hk, exception_ok, rok_bind]
  exact Raises.error _ _

theorem with_reach_t (env0 : Environment) (D : Dispatcher) (C : Term) (hC : C = ctxF .nil)
    (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil → ∃ env', Reach env (D.call f #[]) v env') :
    ∃ env', Reach env0 (Elixir.Decimal.Context.«with/2» D C f) v env' := by
  subst hC
  obtain ⟨w, hw⟩ := put_reach D ctxKey (ctxF .nil) env0
  obtain ⟨env2, h2⟩ := hbody _ (ctxVal_put_u env0 _ (ctxF_ne_undefined _))
  have hv : Elixir.Decimal.Context.«validate!/1» (ctxF .nil) = .ok (.atom "ok") := validate_ctx []
  simp only [Elixir.Decimal.Context.«with/2», ctx_keys_struct, hf, Result.ofExcept_ok, Term.true, rguard_true,
    hv, rok_bind]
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

/-- What the function a trapped law runs does: it raises the `Decimal.Error`
of a trapped signal and leaves the signal as the only flag. -/
def RaisesT (r : Result Term) (env : Environment) (a : String) (reason : Term) : Prop :=
  ∃ env1, Raises env r (.error (errT a reason)) env1 ∧ ctxVal env1 = ctxF (.list [.atom a])

theorem trapped_reach (env0 : Environment) (n : Nat) (f : Term) (a : String) (reason : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil →
      RaisesT ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env a reason) :
    ∃ env', Reach env0 («trapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f)
      (.tuple #[.atom a, reason, .list [.atom a]]) env' := by
  simp only [«trapped/1», pure_bind]
  apply with_reach_t env0 _ _ (id rfl) _ rfl
  intro env henv
  obtain ⟨env1, h1, he1⟩ := hbody env henv
  refine ⟨env1, ?_⟩
  simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-trapped/1-fun-0-/0».call, «-trapped/1-fun-0-/1»]
  exact rescue_reach _ f h1 he1 (ctx_keys_flags1 _) (sort_one a)


theorem seq_trapped (n : Nat) (f : Term) (a : String) (reason : Term) (k : Term → Result Term) (w : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil →
      RaisesT ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env a reason)
    (hk : k (.tuple #[.atom a, reason, .list [.atom a]]) = .ok w) :
    Lynx.sequential («trapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f >>= k) = .ok w := by
  obtain ⟨env', h⟩ := trapped_reach {} n f a reason hbody
  have h2 : Reach env' (k (.tuple #[.atom a, reason, .list [.atom a]])) w env' := by rw [hk]; exact Reach.ok _ _
  exact seq_reach (Reach.bind h h2)

theorem trapped_then (env0 : Environment) (n : Nat) (f : Term) (a : String) (reason : Term)
    (k : Term → Result Term) (w : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil →
      RaisesT ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env a reason)
    (hk : ∀ env, ∃ env', Reach env (k (.tuple #[.atom a, reason, .list [.atom a]])) w env') :
    ∃ env', Reach env0 («trapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f >>= k) w env' := by
  obtain ⟨env1, h⟩ := trapped_reach env0 n f a reason hbody
  obtain ⟨env2, h2⟩ := hk env1
  exact ⟨env2, Reach.bind h h2⟩

/-- What the function an untrapped raising law runs does: it raises the
`Decimal.Error` of a signal and leaves a context without traps whose only flag
is the signal. -/
def RaisesU (r : Result Term) (env : Environment) (a : String) (reason : Term) : Prop :=
  ∃ env1 E1, Raises env r (.error (errT a reason)) env1 ∧ ctxVal env1 = .map E1 ∧ UCtx E1 (.list [.atom a])

theorem untrapped_raise_reach (env0 : Environment) (n : Nat) (f : Term) (a : String) (reason : Term)
    (hbody : ∀ env E, UCtx E .nil → ctxVal env = .map E →
      RaisesU ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env a reason) :
    ∃ env', Reach env0 («untrapped_raise/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f)
      (.tuple #[.atom a, reason, .list [.atom a]]) env' := by
  simp only [«untrapped_raise/1», pure_bind]
  apply with_reach_u env0 _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) _ rfl
  intro env henv
  obtain ⟨env1, E1, h1, he1, hE1⟩ := hbody env _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) henv
  refine ⟨env1, ?_⟩
  simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-untrapped_raise/1-fun-0-/0».call,
    «-untrapped_raise/1-fun-0-/1»]
  exact rescue_reach _ f h1 he1 (uk_flags hE1) (sort_one a)

theorem untrapped_raise_then (env0 : Environment) (n : Nat) (f : Term) (a : String) (reason : Term)
    (k : Term → Result Term) (w : Term)
    (hbody : ∀ env E, UCtx E .nil → ctxVal env = .map E →
      RaisesU ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env a reason)
    (hk : ∀ env, ∃ env', Reach env (k (.tuple #[.atom a, reason, .list [.atom a]])) w env') :
    ∃ env', Reach env0 («untrapped_raise/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f >>= k)
      w env' := by
  obtain ⟨env1, h⟩ := untrapped_raise_reach env0 n f a reason hbody
  obtain ⟨env2, h2⟩ := hk env1
  exact ⟨env2, Reach.bind h h2⟩

/-- `compare_nan/1` under a context without traps or flags records the
invalid operation and raises its `Decimal.Error` all the same, with the reason
`"operation on NaN"`. -/
theorem compare_nan_raises_u (m : Nat) {E : List (Term × Term)} (h : UCtx E .nil) (num : Term)
    (env : Environment) (henv : ctxVal env = .map E) :
    RaisesU («compare_nan/1» (Dispatcher.ofTable Erlang.program.fun_table m) num) env "invalid_operation"
      (Lynx.Term.bitstring ⟨#[111, 112, 101, 114, 97, 116, 105, 111, 110, 32, 111, 110, 32, 78, 97, 78]⟩ 0
        (Lynx.Term.Bitstring.valid_aligned _)) := by
  refine ⟨_, Term.mapPut (.atom "flags") (.list [.atom "invalid_operation"]) E, ?_,
    ctxVal_put_u env _ (by simp), h.put _⟩
  rw [«compare_nan/1», bind_assoc]
  refine Reach.bind_raises (signal_reach _ h "invalid_operation" _ num env henv) ?_
  simp only [rok_bind, pure_bind]
  rw [exception_ok]
  exact Raises.error _ _

end DecimalLaws
