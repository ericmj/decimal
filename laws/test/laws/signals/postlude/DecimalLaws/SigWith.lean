module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import Elixir.Decimal.SignalsLawsTest
public import Erlang.program
public import DecimalLaws.SigCtx

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`untrapped/1` from a fresh process runs its function under a context without
traps and pairs what it returns with the flags it leaves, sorted
(`untrapped_reach`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SignalsLawsTest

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

/-- What the function an untrapped law runs leaves: a value, and a context
with the given flags in the process dictionary. -/
def Leaves (r : Result Term) (env : Environment) (v F : Term) : Prop :=
  ∃ env1 E1, Reach env r v env1 ∧ ctxVal env1 = .map E1 ∧ UCtx E1 F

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
  simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-untrapped/1-fun-0-/0».call,
    «-untrapped/1-fun-0-/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  simp only [rok_bind, uk_flags hE1, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

theorem seq_untrapped (n : Nat) (f v F F' : Term) (k : Term → Result Term) (w : Term)
    (hbody : ∀ env E, UCtx E .nil → ctxVal env = .map E →
      Leaves ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env v F)
    (hs : Erlang.lists.«sort/1» F = .ok F')
    (hk : k (.tuple #[v, F']) = .ok w) :
    Lynx.sequential («untrapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f >>= k) = .ok w := by
  obtain ⟨env', h⟩ := untrapped_reach {} n f v F F' hbody hs
  have h2 : Reach env' (k (.tuple #[v, F'])) w env' := by rw [hk]; exact Reach.ok _ _
  exact seq_reach (Reach.bind h h2)

theorem untrapped_then (env0 : Environment) (n : Nat) (f v F F' : Term) (k : Term → Result Term) (w : Term)
    (hbody : ∀ env E, UCtx E .nil → ctxVal env = .map E →
      Leaves ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) env v F)
    (hs : Erlang.lists.«sort/1» F = .ok F')
    (hk : ∀ env, ∃ env', Reach env (k (.tuple #[v, F'])) w env') :
    ∃ env', Reach env0 («untrapped/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) f >>= k) w env' := by
  obtain ⟨env1, h⟩ := untrapped_reach env0 n f v F F' hbody hs
  obtain ⟨env2, h2⟩ := hk env1
  exact ⟨env2, Reach.bind h h2⟩

/-- The `error/4` macro on an untrapped signal under a context without flags
returns the operation's result and leaves the signal in the flags. -/
theorem signal_leaves (D : Dispatcher) {E : List (Term × Term)} (h : UCtx E .nil) (a : String)
    (reason R : Term) (env : Environment) (henv : ctxVal env = .map E) (k : Term → Result Term)
    (hk : k (.tuple #[.atom "ok", R]) = .ok R) :
    Leaves («handle_error/4» D (.atom a) reason R (.atom "nil") >>= k) env R (.list [.atom a]) := by
  have r := signal_reach D h a reason R env henv
  refine ⟨_, Term.mapPut (.atom "flags") (.list [.atom a]) E, Reach.bind r ?_, ctxVal_put_u env _ (by simp),
    h.put _⟩
  rw [hk]
  exact Reach.ok _ _

theorem reach_ofExcept (env : Environment) (r : Except Exception Term) (v : Term) (h : r = .ok v) :
    Reach env (Result.ofExcept r) v env := by
  rw [h]; exact Reach.ok _ _

theorem reach_bind_ex {env env1 : Environment} {r : Result Term} {v w : Term} {k : Term → Result Term}
    (h : Reach env r v env1) (hk : ∃ env2, Reach env1 (k v) w env2) : ∃ env2, Reach env (r >>= k) w env2 := by
  obtain ⟨env2, h2⟩ := hk
  exact ⟨env2, Reach.bind h h2⟩

theorem sort_one (a : String) : Erlang.lists.«sort/1» (.list [.atom a]) = .ok (.list [.atom a]) := by
  rw [Erlang.lists.«sort/1»]
  rfl

theorem sign_spec {s : Term} (h : s.isMember [Term.integer 1, Term.integer (-1)] = Term.true) :
    s = .integer 1 ∨ s = .integer (-1) := by
  cases s <;> simp_all [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
    Term.Compare.compareStep]
  rename_i i
  by_cases h1 : i = 1 <;> simp_all

end DecimalLaws
