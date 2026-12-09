module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import Elixir.Decimal.Error
public import Elixir.Decimal.SqrtLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Ctx
public import DecimalLaws.AnyCtx

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`flags_after/1` and `trapped/1` run their function under `Context.with/2` with
the default context, which from any environment puts the default context
without flags in the process dictionary (`with_reach_d`).

A function that returns `v` and leaves the default context with flags `F`
(`Records`) makes `flags_after/1` return `v` and `F` sorted
(`flags_after_reach`), and a law that runs `Decimal.sqrt/1` on `decimal(x)`
under it holds once its check accepts that pair (`sqrt_flags_ensures`).

A computation that raises an exception leaves an environment (`Raises`), and
`Result.tryWith` hands the exception to its handler. A trapped signal under
the default context records the signal and raises its `Decimal.Error`
(`trap_raises`), which `trapped/1` turns into its signal, its reason and the
flags, sorted (`trapped_reach`).

`untrapped/1` runs its function under a context without traps (`UCtx`,
`with_reach_u`). A signal under it is recorded in the flags and the
operation's result returned (`signal_leaves`), and a function that returns `v`
and leaves flags `F` (`Leaves`) makes `untrapped/1` return `v` and `F` sorted
(`untrapped_reach`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SqrtLawsTest

theorem ctx_keys_flags1 (F : Term) : Term.getMapKeys [.atom "flags"] (ctxF F) = [F] := id rfl

theorem ctxVal_put_d (env : Environment) (F : Term) :
    ctxVal { env with pdict := Term.mapPut ctxKey (ctxF F) env.pdict } = ctxF F := by
  simp only [ctxVal, lookupCtx]
  rw [lookup_mapPut]
  simp [ctxF]

/-- `Context.with/2` with the default context runs the function with the
default context without flags in the process dictionary. -/
theorem with_reach_d (env0 : Environment) (D : Dispatcher) (C : Term) (hC : C = ctxF .nil)
    (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil → ∃ env', Reach env (D.call f #[]) v env') :
    ∃ env', Reach env0 (Elixir.Decimal.Context.«with/2» D C f) v env' := by
  subst hC
  obtain ⟨w, hw⟩ := put_reach D ctxKey (ctxF .nil) env0
  obtain ⟨env2, h2⟩ := hbody _ (ctxVal_put_d env0 _)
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

theorem reach_ofExcept (env : Environment) (r : Except Exception Term) (v : Term) (h : r = .ok v) :
    Reach env (Result.ofExcept r) v env := by
  rw [h]; exact Reach.ok _ _

theorem reach_bind_ex {env env1 : Environment} {r : Result Term} {v w : Term} {k : Term → Result Term}
    (h : Reach env r v env1) (hk : ∃ env2, Reach env1 (k v) w env2) : ∃ env2, Reach env (r >>= k) w env2 := by
  obtain ⟨env2, h2⟩ := hk
  exact ⟨env2, Reach.bind h h2⟩

/-- From `env`, `r` returns `v` and leaves the default context with flags `F`
in the process dictionary. -/
def Records (r : Result Term) (env : Environment) (v F : Term) : Prop :=
  ∃ env1, Reach env r v env1 ∧ ctxVal env1 = ctxF F

theorem records_ok (env : Environment) (v : Term) (h : ctxVal env = ctxF .nil) :
    Records (.ok v) env v .nil :=
  ⟨env, Reach.ok _ _, h⟩

/-- `flags_after/1` of a function that, from the default context without
flags, returns `v` and leaves flags `F`, returns `v` and `F` sorted. -/
theorem flags_after_reach (env0 : Environment) (n : Nat) (f v F F' : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil →
      Records ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env v F)
    (hs : Erlang.lists.«sort/1» F = .ok F') :
    ∃ env', Reach env0 («flags_after/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f)
      (.tuple #[v, F']) env' := by
  simp only [«flags_after/1», pure_bind]
  apply with_reach_d env0 _ _ (id rfl) _ rfl
  intro env henv
  obtain ⟨env1, h1, he1⟩ := hbody env henv
  refine ⟨env1, ?_⟩
  simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-flags_after/1-fun-0-/0».call,
    «-flags_after/1-fun-0-/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  simp only [rok_bind, ctx_keys_flags1, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

theorem sort_nil : Erlang.lists.«sort/1» .nil = .ok .nil := by
  rw [Erlang.lists.«sort/1»]
  rfl

theorem sort_one (a : String) : Erlang.lists.«sort/1» (.list [.atom a]) = .ok (.list [.atom a]) := by
  rw [Erlang.lists.«sort/1»]
  rfl

theorem sort_inexact_rounded :
    Erlang.lists.«sort/1» (atoms ["inexact", "rounded"]) = .ok (atoms ["inexact", "rounded"]) := by
  have l : atoms ["inexact", "rounded"] = .cons (.atom "inexact") (.cons (.atom "rounded") .nil) := rfl
  have c : Erlang.erlang.«=</2» (.atom "inexact") (.atom "rounded") = .ok Term.true := by
    simp only [Erlang.erlang.«=</2», Term.compare_atoms]
    rfl
  rw [l, Erlang.lists.«sort/1»]
  · simp only [c, guard_true, Term.true]; rfl
  all_goals (intro _ h; cases h)

theorem sort_rounded_inexact :
    Erlang.lists.«sort/1» (atoms ["rounded", "inexact"]) = .ok (atoms ["inexact", "rounded"]) := by
  have l : atoms ["rounded", "inexact"] = .cons (.atom "rounded") (.cons (.atom "inexact") .nil) := rfl
  have c : Erlang.erlang.«=</2» (.atom "rounded") (.atom "inexact") = .ok Term.false := by
    simp only [Erlang.erlang.«=</2», Term.compare_atoms]
    rfl
  rw [l, Erlang.lists.«sort/1»]
  · simp only [c, guard_false, Term.false]; rfl
  all_goals (intro _ h; cases h)

theorem flags_after_then (env0 : Environment) (n : Nat) (f v F F' : Term) (k : Term → Result Term) (w : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil →
      Records ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env v F)
    (hs : Erlang.lists.«sort/1» F = .ok F')
    (hk : ∀ env, ∃ env', Reach env (k (.tuple #[v, F'])) w env') :
    ∃ env', Reach env0 («flags_after/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f >>= k) w env' := by
  obtain ⟨env1, h⟩ := flags_after_reach env0 n f v F F' hbody hs
  obtain ⟨env2, h2⟩ := hk env1
  exact ⟨env2, Reach.bind h h2⟩

/-- The ensures of `sqrt_flags` holds when `decimal(x)` is `d`, `Decimal.sqrt/1`
on `d` from the default context without flags returns `v` and leaves flags `F`
at every depth from `b`, and `exact_flags?/2` accepts `v` and `F` sorted. -/
theorem sqrt_flags_ensures (x d v F F' : Term) (b : Nat) (hd : Elixir.DecimalLaws.«decimal/1» x = .ok d)
    (hbody : ∀ n, b ≤ n → ∀ env, ctxVal env = ctxF .nil →
      Records (Elixir.Decimal.«sqrt/1» (Dispatcher.ofTable Erlang.program.fun_table n) d) env v F)
    (hs : Erlang.lists.«sort/1» F = .ok F')
    (hk : «exact_flags?/2» (.tuple #[v, F']) x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_flags:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  refine ⟨b + 2, fun depth hdep => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «sqrt_flags:ensures/1», pure_bind]
  suffices h : ∃ env', Reach {} _ Term.true env' by
    obtain ⟨env', h⟩ := h
    exact seq_reach h
  apply flags_after_then {} (n + 1) _ v F F' (hs := hs)
  case hbody =>
    intro env henv
    simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-sqrt_flags:ensures/1-fun-0-/0».call,
      «-sqrt_flags:ensures/1-fun-0-/1», hd, Result.ofExcept_ok, rok_bind]
    exact hbody _ (by omega) env henv
  case hk =>
    intro env
    rw [hk]
    exact ⟨env, Reach.ok _ _⟩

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

theorem ne_exact_cons_nil (a b : Term) : Erlang.erlang.«=/=/2» (.cons a b) .nil = .ok Term.true := by
  simp only [Erlang.erlang.«=/=/2», Term.equalExact_eq_decide, Term.fuel]
  simp [Term.compareExact, Term.Compare.compareStep]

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

/-- What a function does that raises the `Decimal.Error` of signal `a` with
`reason` and leaves the default context with the signal as its only flag. -/
def RaisesT (r : Result Term) (env : Environment) (a : String) (reason : Term) : Prop :=
  ∃ env1, Raises env r (.error (errT a reason)) env1 ∧ ctxVal env1 = ctxF (.list [.atom a])

/-- A trapped signal under the default context without flags raises the
`Decimal.Error` of the signal and leaves the signal in the flags. -/
theorem trap_raises (m : Nat) {a : String} (ha : Trapped a) (reason R : Term) (env : Environment)
    (henv : ctxVal env = ctxF .nil) (k : Term → Result Term)
    (hk : k (.tuple #[.atom "error", .list [.tuple #[.atom "signal", .atom a], .tuple #[.atom "reason", reason]]]) =
      (Elixir.Decimal.Error.«exception/1» (Dispatcher.ofTable Erlang.program.fun_table m)
        (.list [.tuple #[.atom "signal", .atom a], .tuple #[.atom "reason", reason]]) >>= fun s =>
          .error (.error s))) :
    RaisesT («handle_error/4» (Dispatcher.ofTable Erlang.program.fun_table m) (.atom a) reason R
      (.atom "nil") >>= k) env a reason := by
  refine ⟨_, Reach.bind_raises (trap_reach _ ha reason R env henv) ?_, ctxVal_put_d env _⟩
  rw [hk, exception_ok, rok_bind]
  exact Raises.error _ _

/-- `trapped/1` of a function that, from the default context without flags,
raises the `Decimal.Error` of signal `a` with `reason` and leaves the signal as
the only flag, returns the signal, the reason and the flags. -/
theorem trapped_reach (env0 : Environment) (n : Nat) (f : Term) (a : String) (reason : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil →
      RaisesT ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env a reason) :
    ∃ env', Reach env0 («trapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f)
      (.tuple #[.atom a, reason, .list [.atom a]]) env' := by
  simp only [«trapped/1», pure_bind]
  apply with_reach_d env0 _ _ (id rfl) _ rfl
  intro env henv
  obtain ⟨env1, h1, he1⟩ := hbody env henv
  refine ⟨env1, ?_⟩
  simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-trapped/1-fun-0-/0».call, «-trapped/1-fun-0-/1»]
  refine Raises.tryWith (Raises.bind h1 _) (by nofun) ?_
  have g1 : Erlang.erlang.«map_get/2» (.atom "__struct__") (errT a reason) =
      .ok (.atom "Elixir.Decimal.Error") := id rfl
  have g2 : Erlang.erlang.«==/2» (.atom "Elixir.Decimal.Error") (.atom "Elixir.Decimal.Error") = .ok Term.true :=
    id rfl
  have g3 : Erlang.erlang.«is_map_key/2» (.atom "__exception__") (errT a reason) = .ok Term.true := id rfl
  have g4 : Erlang.erlang.«=:=/2» Term.true (.atom "true") = .ok Term.true := id rfl
  have k1 : Term.getMapKeys [.atom "signal"] (errT a reason) = [.atom a] := id rfl
  have k2 : Term.getMapKeys [.atom "reason"] (errT a reason) = [reason] := id rfl
  simp only [Exception.classTerm, Exception.reason, g1, g2, g3, g4, Result.ofExcept_ok, rok_bind,
    Result.andAlso_eq, Term.true, Result.tryWith_ok, rguard_true, k1, k2, pure_bind, bind_assoc]
  rw [ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  simp only [rok_bind, ctx_keys_flags1, sort_one, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

theorem trapped_then (env0 : Environment) (n : Nat) (f : Term) (a : String) (reason : Term)
    (k : Term → Result Term) (w : Term)
    (hbody : ∀ env, ctxVal env = ctxF .nil →
      RaisesT ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env a reason)
    (hk : ∀ env, ∃ env', Reach env (k (.tuple #[.atom a, reason, .list [.atom a]])) w env') :
    ∃ env', Reach env0 («trapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f >>= k) w env' := by
  obtain ⟨env1, h⟩ := trapped_reach env0 n f a reason hbody
  obtain ⟨env2, h2⟩ := hk env1
  exact ⟨env2, Reach.bind h h2⟩

/-- The entries of a context map with the default precision, rounding, emin
and emax, flags `F` and no traps. -/
structure UCtx (E : List (Term × Term)) (F : Term) : Prop where
  struct : Term.mapLookup E (.atom "__struct__") = some (.atom "Elixir.Decimal.Context")
  prec : Term.mapLookup E (.atom "precision") = some (.integer 34)
  round : Term.mapLookup E (.atom "rounding") = some (.atom "half_up")
  emin : Term.mapLookup E (.atom "emin") = some (.integer (-6143))
  emax : Term.mapLookup E (.atom "emax") = some (.integer 6144)
  flags : Term.mapLookup E (.atom "flags") = some F
  trapsK : Term.mapLookup E (.atom "traps") = some .nil

theorem UCtx.put {E : List (Term × Term)} {F : Term} (h : UCtx E F) (F' : Term) :
    UCtx (Term.mapPut (.atom "flags") F' E) F' where
  struct := by rw [lookup_flags_put]; simpa using h.struct
  prec := by rw [lookup_flags_put]; simpa using h.prec
  round := by rw [lookup_flags_put]; simpa using h.round
  emin := by rw [lookup_flags_put]; simpa using h.emin
  emax := by rw [lookup_flags_put]; simpa using h.emax
  flags := by rw [lookup_flags_put]; simp
  trapsK := by rw [lookup_flags_put]; simpa using h.trapsK

theorem uk_struct {E : List (Term × Term)} {F : Term} (h : UCtx E F) :
    Term.getMapKeys [.atom "__struct__"] (.map E) = [.atom "Elixir.Decimal.Context"] :=
  gmk (by simp [List.mapM_cons, h.struct])

theorem uk_flags {E : List (Term × Term)} {F : Term} (h : UCtx E F) :
    Term.getMapKeys [.atom "flags"] (.map E) = [F] :=
  gmk (by simp [List.mapM_cons, h.flags])

theorem uk_handle {E : List (Term × Term)} {F : Term} (h : UCtx E F) :
    Term.getMapKeys [.atom "__struct__", .atom "flags", .atom "traps"] (.map E) =
      [.atom "Elixir.Decimal.Context", F, .nil] :=
  gmk (by simp [List.mapM_cons, h.struct, h.flags, h.trapsK])

theorem uk_validate {E : List (Term × Term)} {F : Term} (h : UCtx E F) :
    Term.getMapKeys [.atom "__struct__", .atom "emax", .atom "emin", .atom "precision", .atom "rounding"]
      (.map E) = [.atom "Elixir.Decimal.Context", .integer 6144, .integer (-6143), .integer 34,
        .atom "half_up"] :=
  gmk (by simp [List.mapM_cons, h.struct, h.emax, h.emin, h.prec, h.round])

theorem validate_u {E : List (Term × Term)} {F : Term} (h : UCtx E F) :
    Elixir.Decimal.Context.«validate!/1» (.map E) = .ok (.atom "ok") := by
  simp only [Elixir.Decimal.Context.«validate!/1», uk_validate h]
  rfl

theorem ctx_set_reach_u (D : Dispatcher) {E : List (Term × Term)} {F : Term} (h : UCtx E F)
    (env : Environment) :
    Reach env (Elixir.Decimal.Context.«set/1» D (.map E)) (.atom "ok")
      { env with pdict := Term.mapPut ctxKey (.map E) env.pdict } := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) env
  simp only [Elixir.Decimal.Context.«set/1», uk_struct h, validate_u h, Result.ofExcept_ok, rok_bind]
  exact Reach.bind hw (Reach.ok _ _)

theorem ctxVal_put_u (env : Environment) (C : Term) (hC : C ≠ .atom "undefined") :
    ctxVal { env with pdict := Term.mapPut ctxKey C env.pdict } = C := by
  simp only [ctxVal, lookupCtx]
  rw [lookup_mapPut]
  simp only [Option.getD_some]

theorem record_one_u (a : String) :
    «record_signals/4» (.list [.atom a]) .nil .nil (.atom "nil") =
      .ok (.tuple #[.list [.atom a], .atom "nil"]) := by
  have m0 : Erlang.lists.«member/2» (.atom a) Term.nil = .ok (.atom "false") := by
    rw [Erlang.lists.«member/2»]; rfl
  have e0 : Erlang.erlang.«==/2» (.atom "nil") (.atom "nil") = .ok (.atom "true") := rfl
  show «record_signals/4» (.cons (.atom a) .nil) .nil .nil (.atom "nil") = _
  rw [«record_signals/4»]
  simp only [m0, e0, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Lynx.Except.andAlso_true]
  rw [«record_signals/4»]
  rfl

theorem update_flags_u {E : List (Term × Term)} {F : Term} (h : UCtx E F) (F' : Term) :
    Erlang.maps.«update/3» (.atom "flags") F' (.map E) = .ok (.map (Term.mapPut (.atom "flags") F' E)) := by
  have hf := h.flags
  simp only [Term.mapLookup] at hf
  have found : (E.find? fun entry => Term.equalExact (Term.fuel (.atom "flags") entry.1) (.atom "flags")
      entry.1).isSome = true := by
    revert hf; cases E.find? _ <;> simp
  simp only [Erlang.maps.«update/3», found, ite_true]

/-- A signal under a context without traps or flags is recorded in the flags,
and the operation's result returned. -/
theorem signal_reach (D : Dispatcher) {E : List (Term × Term)} (h : UCtx E .nil) (a : String)
    (reason R : Term) (env : Environment) (henv : ctxVal env = .map E) :
    Reach env («handle_error/4» D (.atom a) reason R (.atom "nil")) (.tuple #[.atom "ok", R])
      { env with pdict := Term.mapPut ctxKey (.map (Term.mapPut (.atom "flags") (.list [.atom a]) E)) env.pdict } := by
  have hl : Erlang.erlang.«is_list/1» (.atom a) = .ok Term.false := rfl
  simp only [«handle_error/4», hl, Result.ofExcept_ok, Term.false, rguard_false, «do_handle_error/4»,
    Term.isMember, atom_equalExact, String.reduceEq, decide_false, decide_true, Bool.false_eq_true,
    List.any_cons, List.any_nil, Bool.or_false, Bool.false_or, ite_true, ite_false, Result.guard_eq,
    Result.tryWith_ok, Term.atom.injEq, imp_self, reduceCtorEq, forall_const]
  rw [ctx_get_bind]
  refine Reach.get ?_
  rw [henv]
  simp only [rok_bind, uk_handle h, record_one_u, Result.ofExcept_ok, Term.list_cons, Term.list_nil,
    ne_exact_cons_nil, Term.true, Erlang.erlang.«is_map/1», update_flags_u h]
  rw [record_one_u]
  have ne1 : Erlang.erlang.«=/=/2» (.list [.atom a]) .nil = .ok Term.true := ne_exact_cons_nil _ _
  simp only [Result.ofExcept_ok, rok_bind, ne1, Term.true, Result.tryWith_ok, bind_assoc]
  exact Reach.bind (ctx_set_reach_u D (h.put _) env) (Reach.ok _ _)

/-- `Context.with/2` with a context without traps runs the function with that
context in the process dictionary. -/
theorem with_reach_u (env0 : Environment) (D : Dispatcher) {E : List (Term × Term)} (h : UCtx E .nil)
    (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = .map E → ∃ env', Reach env (D.call f #[]) v env') :
    ∃ env', Reach env0 (Elixir.Decimal.Context.«with/2» D (.map E) f) v env' := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) env0
  obtain ⟨env2, h2⟩ := hbody _ (ctxVal_put_u env0 (.map E) (by simp))
  simp only [Elixir.Decimal.Context.«with/2», uk_struct h, hf, Result.ofExcept_ok, Term.true, rguard_true,
    validate_u h, rok_bind]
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

/-- From `env`, `r` returns `v` and leaves a context without traps whose
flags are `F` in the process dictionary. -/
def Leaves (r : Result Term) (env : Environment) (v F : Term) : Prop :=
  ∃ env1 E1, Reach env r v env1 ∧ ctxVal env1 = .map E1 ∧ UCtx E1 F

/-- `untrapped/1` of a function that, from a context without traps or flags,
returns `v` and leaves flags `F`, returns `v` and `F` sorted. -/
theorem untrapped_reach (env0 : Environment) (n : Nat) (f v F F' : Term)
    (hbody : ∀ env E, UCtx E .nil → ctxVal env = .map E →
      Leaves ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env v F)
    (hs : Erlang.lists.«sort/1» F = .ok F') :
    ∃ env', Reach env0 («untrapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f)
      (.tuple #[v, F']) env' := by
  simp only [«untrapped/1», pure_bind]
  apply with_reach_u env0 _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) _ rfl
  intro env henv
  obtain ⟨env1, E1, h1, he1, hE1⟩ := hbody env _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) henv
  refine ⟨env1, ?_⟩
  simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-untrapped/1-fun-0-/0».call,
    «-untrapped/1-fun-0-/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  simp only [rok_bind, uk_flags hE1, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

theorem untrapped_then (env0 : Environment) (n : Nat) (f v F F' : Term) (k : Term → Result Term) (w : Term)
    (hbody : ∀ env E, UCtx E .nil → ctxVal env = .map E →
      Leaves ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env v F)
    (hs : Erlang.lists.«sort/1» F = .ok F')
    (hk : ∀ env, ∃ env', Reach env (k (.tuple #[v, F'])) w env') :
    ∃ env', Reach env0 («untrapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f >>= k) w env' := by
  obtain ⟨env1, h⟩ := untrapped_reach env0 n f v F F' hbody hs
  obtain ⟨env2, h2⟩ := hk env1
  exact ⟨env2, Reach.bind h h2⟩

/-- A signal under a context without traps or flags, followed by the match
every caller of `error/4` makes on its reply, returns the operation's result
and leaves the signal in the flags. -/
theorem signal_leaves (D : Dispatcher) {E : List (Term × Term)} (h : UCtx E .nil) (a : String)
    (reason R : Term) (env : Environment) (henv : ctxVal env = .map E) (k : Term → Result Term)
    (hk : k (.tuple #[.atom "ok", R]) = .ok R) :
    Leaves («handle_error/4» D (.atom a) reason R (.atom "nil") >>= k) env R (.list [.atom a]) := by
  have r := signal_reach D h a reason R env henv
  refine ⟨_, Term.mapPut (.atom "flags") (.list [.atom a]) E, Reach.bind r ?_, ctxVal_put_u env _ (by simp),
    h.put _⟩
  rw [hk]
  exact Reach.ok _ _

end DecimalLaws
