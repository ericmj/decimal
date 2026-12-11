module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.Digits

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

namespace DecimalLaws
open Elixir.Decimal

/-- A list of atoms. -/
def atoms (names : List String) : Term := Term.list (names.map Term.atom)

@[simp] theorem atoms_nil : atoms [] = .nil := id rfl

@[simp] theorem atoms_cons (a : String) (L : List String) : atoms (a :: L) = .cons (.atom a) (atoms L) := id rfl

abbrev traps : Term := Term.list [.atom "invalid_operation", .atom "division_by_zero"]

/-- The context `Context.get/0` returns when the process dictionary holds none.
The translation lists the fields of this literal in the order the BEAM gives
them, which follows the order their atoms were created in, so the proofs read
its fields by key and never write it out. -/
def ctxDefault : Term :=
  match Elixir.Decimal.Context.«get/0» (Dispatcher.ofTable [] 0) with
  | .get next =>
    match next {} with
    | .ok v => v
    | _ => .nil
  | _ => .nil

/-- The fields of the default context. -/
def ctxEntries : List (Term × Term) :=
  match ctxDefault with
  | .map entries => entries
  | _ => []

/-- The default context with the given flags. -/
def ctxF (F : Term) : Term := .map (Term.mapPut (.atom "flags") F ctxEntries)

theorem dec_keys4 (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "exp", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer e, .integer s] := id rfl

theorem dec_keys_coef (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c] := id rfl

theorem dec_keys_struct (s c e : Int) :
    Term.getMapKeys [.atom "__struct__"] (dec s c e) = [.atom "Elixir.Decimal"] := id rfl

theorem dec_keys_exp (s c e : Int) :
    Term.getMapKeys [.atom "exp"] (dec s c e) = [.integer e] := id rfl

theorem ctx_keys_struct (F : Term) :
    Term.getMapKeys [.atom "__struct__"] (ctxF F) = [.atom "Elixir.Decimal.Context"] := id rfl

theorem ctx_keys_precision (F : Term) :
    Term.getMapKeys [.atom "precision"] (ctxF F) = [.integer 34] := id rfl

theorem ctx_keys_rounding (F : Term) :
    Term.getMapKeys [.atom "rounding"] (ctxF F) = [.atom "half_up"] := id rfl

theorem ctx_keys_emax (F : Term) :
    Term.getMapKeys [.atom "emax"] (ctxF F) = [.integer 6144] := id rfl

theorem ctx_keys_emin (F : Term) :
    Term.getMapKeys [.atom "emin"] (ctxF F) = [.integer (-6143)] := id rfl

theorem ctx_keys_flags (F : Term) :
    Term.getMapKeys [.atom "__struct__", .atom "flags", .atom "traps"] (ctxF F) =
      [.atom "Elixir.Decimal.Context", F, traps] := id rfl

theorem ctx_keys_etiny (F : Term) :
    Term.getMapKeys [.atom "__struct__", .atom "emin", .atom "precision"] (ctxF F) =
      [.atom "Elixir.Decimal.Context", .integer (-6143), .integer 34] := id rfl

abbrev ctxKey : Term := .atom "$decimal_context"

/-- The value `:erlang.get/1` reads for the context key. -/
def lookupCtx (env : Environment) : Term :=
  (env.pdict.findSome? fun (stored, value) =>
    if Term.equalExact (Term.fuel ctxKey stored) ctxKey stored then some value else none).getD
    (.atom "undefined")

/-- The context `Context.get/0` returns. -/
def ctxVal (env : Environment) : Term :=
  match lookupCtx env with
  | .atom "undefined" => ctxF .nil
  | v => v

/-- Environments whose context is the default one with some flags. -/
def GoodEnv (env : Environment) : Prop := ∃ G : List String, ctxVal env = ctxF (atoms G)

theorem ctx_get_bind (d : Dispatcher) (f : Term → Result α) :
    (Elixir.Decimal.Context.«get/0» d >>= f) = Result.get (fun env => f (ctxVal env)) := by
  show Result.get _ = Result.get _
  congr 1
  funext env
  simp only [ctxVal, lookupCtx, Result.bind]
  generalize (List.findSome? _ env.pdict).getD (Term.atom "undefined") = t
  cases t <;> try rfl
  rename_i name
  by_cases h : name = "undefined"
  · subst h; rfl
  · split
    · rename_i heq; simp at heq; contradiction
    · split
      · rename_i heq; simp at heq; contradiction
      · rfl

theorem lookup_mapPut (pdict : List (Term × Term)) (v : Term) :
    (( Term.mapPut ctxKey v pdict).findSome? fun (stored, value) =>
      if Term.equalExact (Term.fuel ctxKey stored) ctxKey stored then some value else none) = some v := by
  induction pdict with
  | nil => simp [Term.mapPut]
  | cons entry rest ih =>
    obtain ⟨k, w⟩ := entry
    simp only [Term.mapPut]
    simp only [Term.equalExact_eq_decide, decide_eq_true_eq] at ih ⊢
    by_cases h : Term.compareExact (Term.fuel ctxKey k) ctxKey k = .eq
    · simp [h, List.findSome?]
    · simp [h, List.findSome?]
      simpa using ih

theorem atom_equalExact (a b : String) :
    Term.equalExact (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b) = decide (a = b) := by
  simp [Term.compareExact_atoms]

theorem member_atoms (a : String) (G : List String) :
    Erlang.lists.«member/2» (.atom a) (atoms G) = .ok (if a ∈ G then Term.true else Term.false) := by
  induction G with
  | nil => rfl
  | cons b G ih =>
    simp only [atoms_cons] at ih ⊢
    rw [Erlang.lists.«member/2»]
    rw [atom_equalExact]
    by_cases h : a = b
    · subst h; simp
    · simp [h, ih]

/-- The signals the rounding of a finite result raises, none of them trapped by default. -/
def okSig (a : String) : Prop :=
  a = "inexact" ∨ a = "rounded" ∨ a = "overflow" ∨ a = "underflow" ∨ a = "subnormal" ∨ a = "clamped"

def recF : List String → List String → List String
  | [], G => G
  | a :: L, G => recF L (if a ∈ G then G else a :: G)

theorem record_signals_ok (L G : List String) (hL : ∀ a ∈ L, okSig a) :
    «record_signals/4» (atoms L) (atoms G) traps (.atom "nil") =
      .ok (.tuple #[atoms (recF L G), .atom "nil"]) := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih =>
    have ha := hL a (by simp)
    have ih' := ih (if a ∈ G then G else a :: G) (fun b hb => hL b (by simp [hb]))
    rw [atoms_cons, «record_signals/4»]
    simp only [member_atoms, bind, Except.bind]
    have nt : ¬ (a = "invalid_operation" ∨ a = "division_by_zero") := by
      unfold okSig at ha; intro h; rcases h with h | h <;> subst h <;> simp at ha
    have mt : Erlang.lists.«member/2» (.atom a) traps = .ok Term.false := by
      have := member_atoms a ["invalid_operation", "division_by_zero"]
      rw [show traps = atoms ["invalid_operation", "division_by_zero"] from rfl, this]
      simp at nt ⊢; simp [nt]
    by_cases hg : a ∈ G
    · simp only [hg, ite_true] at ih' ⊢
      simp [mt, ih', recF, hg]
    · simp only [hg, ite_false] at ih' ⊢
      simp [mt, recF, hg]
      simpa using ih'

def WritesAt (env : Environment) (r : Result Term) (v : Term) : Prop :=
  ∀ k : Term → Result Term, ∃ env', GoodEnv env' ∧ (r >>= k).run env [] = (k v).run env' []

/-- From every good environment, `r` returns `v` and leaves a good environment. -/
def Writes (r : Result Term) (v : Term) : Prop := ∀ env, GoodEnv env → WritesAt env r v

theorem writes_ok (v : Term) : Writes (.ok v) v := by
  intro env good k
  exact ⟨env, good, rfl⟩

theorem writes_bind {r : Result Term} {v w : Term} {f : Term → Result Term}
    (hr : Writes r v) (hf : Writes (f v) w) : Writes (r >>= f) w := by
  intro env good k
  obtain ⟨env1, good1, run1⟩ := hr env good (fun x => f x >>= k)
  obtain ⟨env2, good2, run2⟩ := hf env1 good1 k
  refine ⟨env2, good2, ?_⟩
  rw [bind_assoc, run1, run2]

theorem good_empty : GoodEnv {} := by
  refine ⟨[], ?_⟩
  simp only [ctxVal, lookupCtx, atoms_nil]
  rfl

theorem seq_writes (r : Result Term) (v : Term) (h : Writes r v) : Lynx.sequential r = Lynx.Outcome.ok v := by
  obtain ⟨env', -, hr⟩ := h {} good_empty pure
  unfold Lynx.sequential
  rw [← bind_pure r, hr]
  simp

theorem writes_ctx_get (D : Dispatcher) (body : Term → Result Term) (v : Term)
    (h : ∀ G, Writes (body (ctxF (atoms G))) v) :
    Writes (Elixir.Decimal.Context.«get/0» D >>= body) v := by
  intro env good k
  obtain ⟨G, hG⟩ := good
  rw [bind_assoc, ctx_get_bind, Result.get_continuation_apply, hG]
  exact h G env ⟨G, hG⟩ k

theorem goodEnv_put (env : Environment) (G : List String) :
    GoodEnv { env with pdict := Term.mapPut ctxKey (ctxF (atoms G)) env.pdict } := by
  refine ⟨G, ?_⟩
  simp only [ctxVal, lookupCtx]
  rw [lookup_mapPut]
  rfl

theorem validate_ctx (G : List String) :
    Elixir.Decimal.Context.«validate!/1» (ctxF (atoms G)) = .ok (.atom "ok") := by
  rfl

theorem ne_exact_cases (a b : Term) :
    Erlang.erlang.«=/=/2» a b = .ok Term.false ∨ Erlang.erlang.«=/=/2» a b = .ok Term.true := by
  simp only [Erlang.erlang.«=/=/2»]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem get_bind (f : Environment → Result α) : (get >>= f : Result α) = Result.get f := id rfl

theorem set_bind (e : Environment) (f : PUnit → Result α) : (set e >>= f : Result α) = Result.set e (f ⟨⟩) := id rfl

theorem rget_bind (g : Environment → Result α) (f : α → Result β) :
    (Result.get g >>= f) = Result.get (fun e => g e >>= f) := id rfl

theorem rset_bind (e : Environment) (r : Result α) (f : α → Result β) :
    (Result.set e r >>= f) = Result.set e (r >>= f) := id rfl

theorem is_map_ctx (F : Term) : Erlang.erlang.«is_map/1» (ctxF F) = .ok Term.true := id rfl

theorem isMember_ctx (F : Term) :
    (ctxF F).isMember [Term.atom "false", Term.atom "nil"] = .atom "false" := by
  simp only [Term.isMember, Term.equalExact_eq_decide, Term.fuel, ctxF]
  simp [Term.compareExact, Term.Compare.compareStep]

theorem update_ctx (F F' : Term) :
    Erlang.maps.«update/3» (.atom "flags") F' (ctxF F) = .ok (ctxF F') := id rfl

theorem ctx_set_writes (d : Dispatcher) (G : List String) :
    Writes (Elixir.Decimal.Context.«set/1» d (ctxF (atoms G))) (.atom "ok") := by
  intro env good k
  refine ⟨_, goodEnv_put env G, ?_⟩
  simp only [Elixir.Decimal.Context.«set/1», ctx_keys_struct, validate_ctx, Elixir.Process.«put/2»,
    Erlang.erlang.«put/2», Result.ofExcept_ok, rok_bind, bind_assoc, get_bind, set_bind,
    rget_bind, rset_bind, Result.get_continuation_apply, Result.set_continuation_apply, rok_bind]
  generalize (List.findSome? _ env.pdict).getD (Term.atom "undefined") = t
  split <;> rfl

theorem handle_error_writes (d : Dispatcher) (L G : List String) (hL : ∀ a ∈ L, okSig a) (R : Term) :
    Writes («handle_error/4» d (atoms L) (.atom "nil") R (ctxF (atoms G)))
      (.tuple #[.atom "ok", R]) := by
  cases L with
  | nil => exact writes_ok _
  | cons a L =>
    have rs := record_signals_ok (a :: L) G hL
    rw [atoms_cons] at rs ⊢
    simp only [«handle_error/4», «do_handle_error/4», Erlang.erlang.«is_list/1», Result.guard_eq,
      Result.tryWith_ok, isMember_ctx, Result.ofExcept_ok, ctx_keys_flags, rs, Term.true, Term.false,
      Term.atom.injEq, String.reduceEq, reduceCtorEq, imp_self, pure_bind, rok_bind]
    rcases ne_exact_cases (atoms (recF (a :: L) G)) (atoms G) with h | h
    · simp only [h, Result.ofExcept_ok, rok_bind, Term.false]
      exact writes_ok _
    · simp only [h, Result.ofExcept_ok, rok_bind, is_map_ctx, Result.tryWith_ok, Term.true,
        update_ctx, bind_assoc]
      exact writes_bind (ctx_set_writes d _) (writes_ok _)

end DecimalLaws
