module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx
public import DecimalLaws.Pure
public import DecimalLaws.AnyReach

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
A context with any precision and rounding mode, and the default emin, emax and
traps, is a map whose keys bind those values in any order (`CtxOk`). The code
reads it by key, validates it, and records the signals of a rounding in its
flags (`handle_error_reach`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The rounding modes of a context. -/
inductive Mode where
  | down | half_up | half_even | ceiling | floor | half_down | up
deriving DecidableEq

/-- The atom of a rounding mode. -/
def Mode.name : Mode → String
  | .down => "down"
  | .half_up => "half_up"
  | .half_even => "half_even"
  | .ceiling => "ceiling"
  | .floor => "floor"
  | .half_down => "half_down"
  | .up => "up"

/-- The entries of a context map with precision `P`, rounding mode `m`, flags
`F` and the default emin, emax and traps. -/
structure CtxOk (E : List (Term × Term)) (P : Nat) (m : Mode) (F : Term) : Prop where
  struct : Term.mapLookup E (.atom "__struct__") = some (.atom "Elixir.Decimal.Context")
  prec : Term.mapLookup E (.atom "precision") = some (.integer P)
  round : Term.mapLookup E (.atom "rounding") = some (.atom m.name)
  emin : Term.mapLookup E (.atom "emin") = some (.integer (-6143))
  emax : Term.mapLookup E (.atom "emax") = some (.integer 6144)
  flags : Term.mapLookup E (.atom "flags") = some F
  trapsK : Term.mapLookup E (.atom "traps") = some traps

theorem gmk {E : List (Term × Term)} {keys vals : List Term}
    (s : keys.mapM (Term.mapLookup E) = some vals) :
    Term.getMapKeys keys (.map E) = vals := by
  change (keys.mapM (Term.mapLookup E)).getD [] = vals
  rw [s]; rfl

section keys

variable {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term}

theorem ck_struct (h : CtxOk E P m F) :
    Term.getMapKeys [.atom "__struct__"] (.map E) = [.atom "Elixir.Decimal.Context"] :=
  gmk (by simp [List.mapM_cons, h.struct])

theorem ck_prec (h : CtxOk E P m F) : Term.getMapKeys [.atom "precision"] (.map E) = [.integer P] :=
  gmk (by simp [List.mapM_cons, h.prec])

theorem ck_round (h : CtxOk E P m F) : Term.getMapKeys [.atom "rounding"] (.map E) = [.atom m.name] :=
  gmk (by simp [List.mapM_cons, h.round])

theorem ck_emax (h : CtxOk E P m F) : Term.getMapKeys [.atom "emax"] (.map E) = [.integer 6144] :=
  gmk (by simp [List.mapM_cons, h.emax])

theorem ck_emin (h : CtxOk E P m F) : Term.getMapKeys [.atom "emin"] (.map E) = [.integer (-6143)] :=
  gmk (by simp [List.mapM_cons, h.emin])

theorem ck_flags (h : CtxOk E P m F) :
    Term.getMapKeys [.atom "__struct__", .atom "flags", .atom "traps"] (.map E) =
      [.atom "Elixir.Decimal.Context", F, traps] :=
  gmk (by simp [List.mapM_cons, h.struct, h.flags, h.trapsK])

theorem ck_etiny (h : CtxOk E P m F) :
    Term.getMapKeys [.atom "__struct__", .atom "emin", .atom "precision"] (.map E) =
      [.atom "Elixir.Decimal.Context", .integer (-6143), .integer P] :=
  gmk (by simp [List.mapM_cons, h.struct, h.emin, h.prec])

theorem ck_emax_emin (h : CtxOk E P m F) :
    Term.getMapKeys [.atom "__struct__", .atom "emax", .atom "emin"] (.map E) =
      [.atom "Elixir.Decimal.Context", .integer 6144, .integer (-6143)] :=
  gmk (by simp [List.mapM_cons, h.struct, h.emax, h.emin])

theorem ck_struct_round (h : CtxOk E P m F) :
    Term.getMapKeys [.atom "__struct__", .atom "rounding"] (.map E) =
      [.atom "Elixir.Decimal.Context", .atom m.name] :=
  gmk (by simp [List.mapM_cons, h.struct, h.round])

theorem ck_validate (h : CtxOk E P m F) :
    Term.getMapKeys [.atom "__struct__", .atom "emax", .atom "emin", .atom "precision", .atom "rounding"]
      (.map E) = [.atom "Elixir.Decimal.Context", .integer 6144, .integer (-6143), .integer P, .atom m.name] :=
  gmk (by simp [List.mapM_cons, h.struct, h.emax, h.emin, h.prec, h.round])

end keys

theorem lookup_flags_put (E : List (Term × Term)) (F' : Term) (a : String) :
    Term.mapLookup (Term.mapPut (.atom "flags") F' E) (.atom a) =
      if a = "flags" then some F' else Term.mapLookup E (.atom a) := by
  rw [Term.mapLookup_mapPut]
  by_cases h : a = "flags"
  · subst h; simp
  · simp [Term.compareExact_atoms, h]

theorem CtxOk.put {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F) (F' : Term) :
    CtxOk (Term.mapPut (.atom "flags") F' E) P m F' where
  struct := by rw [lookup_flags_put]; simpa using h.struct
  prec := by rw [lookup_flags_put]; simpa using h.prec
  round := by rw [lookup_flags_put]; simpa using h.round
  emin := by rw [lookup_flags_put]; simpa using h.emin
  emax := by rw [lookup_flags_put]; simpa using h.emax
  flags := by rw [lookup_flags_put]; simp
  trapsK := by rw [lookup_flags_put]; simpa using h.trapsK

theorem isMember_mode (m : Mode) :
    (Term.atom m.name).isMember
      [Term.atom "down", Term.atom "half_up", Term.atom "half_even", Term.atom "ceiling", Term.atom "floor",
        Term.atom "half_down", Term.atom "up"] = Term.true := by
  cases m <;> simp [Mode.name, Term.isMember, atom_equalExact]

theorem validate_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F)
    (hP : 1 ≤ P) : Elixir.Decimal.Context.«validate!/1» (.map E) = .ok (.atom "ok") := by
  rw [Elixir.Decimal.Context.«validate!/1»]
  simp only [ck_validate h, isMember_mode, cmp_gt, Erlang.erlang.«is_integer/1», Term.true,
    Lynx.Except.andAlso_true, Lynx.Except.orElse_true]
  have : (0 : Int) < P := by omega
  have e1 : ∀ n : Int, Erlang.erlang.«==/2» (.integer n) (.atom "infinity") = .ok Term.false := by
    intro n
    simp only [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.fuel]
    simp [Term.compare, Term.Compare.compareStep]
  simp only [this, decide_true, boolT_true, e1, Term.false, Term.true]
  rfl

theorem put_reach (D : Dispatcher) (k v : Term) (env : Environment) :
    ∃ w, Reach env (Elixir.Process.«put/2» D k v) w
      { env with pdict := Term.mapPut k v env.pdict } := by
  have m : ∀ (t : Term) (e : Environment), ∃ w, Reach e (match t with
      | Term.atom "undefined" => pure (Term.atom "nil")
      | «_v_other@1» => pure «_v_other@1» : Result Term) w e := by
    intro t e
    split
    · exact ⟨_, Reach.ok _ _⟩
    · exact ⟨_, Reach.ok _ _⟩
  obtain ⟨w, hw⟩ := m ((env.pdict.findSome? fun (stored, value) =>
    if Term.equalExact (Term.fuel k stored) k stored then some value else none).getD (.atom "undefined"))
    { env with pdict := Term.mapPut k v env.pdict }
  exact ⟨w, Reach.bind (Reach.get (Reach.set (Reach.ok _ _))) hw⟩

theorem ctx_set_reach (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term}
    (h : CtxOk E P m F) (hP : 1 ≤ P) (env : Environment) :
    ∃ env', Reach env (Elixir.Decimal.Context.«set/1» D (.map E)) (.atom "ok") env' := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) env
  refine ⟨{ env with pdict := Term.mapPut ctxKey (.map E) env.pdict }, ?_⟩
  simp only [Elixir.Decimal.Context.«set/1», ck_struct h, validate_any h hP, Result.ofExcept_ok, rok_bind]
  exact Reach.bind hw (Reach.ok _ _)

theorem isMember_map (E : List (Term × Term)) :
    (Term.map E).isMember [Term.atom "false", Term.atom "nil"] = .atom "false" := by
  simp only [Term.isMember, Term.equalExact_eq_decide, Term.fuel]
  simp [Term.compareExact, Term.Compare.compareStep]

theorem update_flags_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F)
    (F' : Term) : Erlang.maps.«update/3» (.atom "flags") F' (.map E) = .ok (.map (Term.mapPut (.atom "flags") F' E)) := by
  have hf := h.flags
  simp only [Term.mapLookup] at hf
  have found : (E.find? fun entry => Term.equalExact (Term.fuel (.atom "flags") entry.1) (.atom "flags")
      entry.1).isSome = true := by
    revert hf; cases E.find? _ <;> simp
  simp only [Erlang.maps.«update/3», found, ite_true]

theorem handle_error_reach (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {G : List String}
    (h : CtxOk E P m (atoms G)) (hP : 1 ≤ P) (L : List String) (hL : ∀ a ∈ L, okSig a) (R : Term)
    (env : Environment) :
    ∃ env', Reach env («handle_error/4» D (atoms L) (.atom "nil") R (.map E)) (.tuple #[.atom "ok", R]) env' := by
  cases L with
  | nil => exact ⟨env, Reach.ok _ _⟩
  | cons a L =>
    have rs := record_signals_ok (a :: L) G hL
    rw [atoms_cons] at rs ⊢
    simp only [«handle_error/4», «do_handle_error/4», Erlang.erlang.«is_list/1», Result.guard_eq,
      Result.tryWith_ok, isMember_map, Result.ofExcept_ok, ck_flags h, rs, Term.true, Term.false,
      Term.atom.injEq, String.reduceEq, reduceCtorEq, imp_self, pure_bind, rok_bind]
    rcases ne_exact_cases (atoms (recF (a :: L) G)) (atoms G) with hn | hn
    · simp only [hn, Result.ofExcept_ok, rok_bind, Term.false]
      exact ⟨env, Reach.ok _ _⟩
    · simp only [hn, Result.ofExcept_ok, rok_bind, Erlang.erlang.«is_map/1», Result.tryWith_ok, Term.true,
        update_flags_any h, bind_assoc]
      obtain ⟨env', hs⟩ := ctx_set_reach D (h.put (atoms (recF (a :: L) G))) hP env
      exact ⟨env', Reach.bind hs (Reach.ok _ _)⟩

end DecimalLaws
