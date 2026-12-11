module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import DecimalLaws.Ctx
public import DecimalLaws.Pure
public import DecimalLaws.AnyReach
public import DecimalLaws.AnyCtx

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
A context with the default precision, rounding, emin and emax, flags `F` and no
traps is a map whose keys bind those values in any order (`UCtx`).
`Context.with/2` from a fresh process runs a function with such a context in
the process dictionary (`with_reach_u`), and an untrapped signal raised under
it is recorded in its flags and the operation's result returned
(`signal_reach`).
-/

namespace DecimalLaws

open Elixir.Decimal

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

theorem ne_exact_cons_nil (a b : Term) : Erlang.erlang.«=/=/2» (.cons a b) .nil = .ok Term.true := by
  simp only [Erlang.erlang.«=/=/2», Term.equalExact_eq_decide, Term.fuel]
  simp [Term.compareExact, Term.Compare.compareStep]

theorem update_flags_u {E : List (Term × Term)} {F : Term} (h : UCtx E F) (F' : Term) :
    Erlang.maps.«update/3» (.atom "flags") F' (.map E) = .ok (.map (Term.mapPut (.atom "flags") F' E)) := by
  have hf := h.flags
  simp only [Term.mapLookup] at hf
  have found : (E.find? fun entry => Term.equalExact (Term.fuel (.atom "flags") entry.1) (.atom "flags")
      entry.1).isSome = true := by
    revert hf; cases E.find? _ <;> simp
  simp only [Erlang.maps.«update/3», found, ite_true]

/-- An untrapped signal under a context without flags records the signal and
returns the operation's result. -/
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

end DecimalLaws
