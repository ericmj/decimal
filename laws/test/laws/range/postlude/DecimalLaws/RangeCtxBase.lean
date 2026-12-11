module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import DecimalLaws.AnyCtx4
public import DecimalLaws.Ctx5
public import DecimalLaws.RangeAddPure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The signals `precision/5` gives when it rounds a coefficient of more than `P`
digits: Rounded, and Inexact too when a dropped digit or the sticky bit is
nonzero (`precision_fl`). A context with any precision, rounding mode, emax and
emin, and traps that trap none of the signals of a rounding, is a map whose
keys bind those values in any order (`CtxR`). The code reads it by key and
validates it, signals recorded in it without flags leave them as its flags
(`handle_error_r`), and `Context.with/2` runs a function with it in the process
dictionary (`with_reach_r`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The signals `do_precision/7` returns, from whether it lost anything. -/
def lostSig (l : Bool) : List String := if l then ["inexact", "rounded"] else ["rounded"]

theorem mod_split (c d : Nat) (hd : 1 ≤ d) :
    (c % 10 ^ d / 10 ^ (d - 1) ≠ 0 ∨ c % 10 ^ (d - 1) ≠ 0) ↔ c % 10 ^ d ≠ 0 := by
  have p := pow10_posA (d - 1)
  have e : 10 ^ d = 10 ^ (d - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
  have mm : c % 10 ^ d % 10 ^ (d - 1) = c % 10 ^ (d - 1) := by rw [e]; exact Nat.mod_mul_right_mod _ _ _
  have dm := Nat.div_add_mod (c % 10 ^ d) (10 ^ (d - 1))
  rw [mm] at dm
  constructor
  · rintro (h | h) h0
    · rw [h0] at h; simp at h
    · rw [h0] at dm
      have : 10 ^ (d - 1) * (0 / 10 ^ (d - 1)) + c % 10 ^ (d - 1) = 0 := by simpa using dm
      omega
  · intro h
    by_cases g : c % 10 ^ d / 10 ^ (d - 1) = 0
    · right; rw [g] at dm; simp at dm; omega
    · left; exact g

theorem do_precision_fl (s : Int) (c P : Nat) (e : Int) (m : Mode) (b : Bool) (hc : P < ndig c) :
    «do_precision/7» (.integer s) (.integer c) (.integer (ndig c)) (.integer e) (.integer P)
      (.atom m.name) (boolT b) =
        .ok (.tuple #[decA (rndC P m s c e b), atoms (lostSig (b || decide (c % 10 ^ (ndig c - P) ≠ 0))),
          .integer P]) := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, ndig c - P = d := ⟨_, rfl⟩
  have d1 : 1 ≤ d := by omega
  have sd := split_eqA c d d1 b
  rw [«do_precision/7»]
  simp only [min_int, Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind,
    show min (ndig c : Int) P = P by omega, show (ndig c : Int) - P = (d : Int) by omega, sd,
    increment_any, isMember_bool, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool, pow10_nat]
  unfold rndC qC
  rw [hd]
  have hl : (!decide (((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int) = 0) || (b || decide (c % 10 ^ (d - 1) ≠ 0))) =
      (b || decide (c % 10 ^ d ≠ 0)) := by
    have ms := mod_split c d d1
    have z : (((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int) = 0) ↔ c % 10 ^ d / 10 ^ (d - 1) = 0 := by omega
    cases b <;> simp only [z, Bool.false_or, Bool.true_or, Bool.or_true] <;>
      rw [Bool.eq_iff_iff] <;> simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] <;> omega
  rw [hl]
  generalize incC m s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1)) (b || decide (c % 10 ^ (d - 1) ≠ 0)) = inc
  generalize (b || decide (c % 10 ^ d ≠ 0)) = lost
  obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, c / 10 ^ d + (if inc = true then 1 else 0) = q1 := ⟨_, rfl⟩
  have sig : Lynx.Except.guard (Except.ok (boolT (!inc)))
      (fun _ => Except.ok (Term.integer ((c / 10 ^ d : Nat) : Int)))
      (fun _ => Erlang.erlang.«+/2» (Term.integer ((c / 10 ^ d : Nat) : Int)) (Term.integer 1)) =
      Except.ok (Term.integer q1) := by
    rw [← hq1]; cases inc <;> simp [boolT, Lynx.Except.guard_ok]
  rw [sig, hq1]
  simp only [Lynx.Except.ok_bind, cmp_eq]
  have hd10 : ((10:Int) ^ P) = ((10 ^ P : Nat) : Int) := by simp
  rw [hd10]
  by_cases top : q1 = 10 ^ P
  · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = true := by simp [top]
    rw [top']
    simp only [div10_nat]
    subst top
    cases lost <;> simp [boolT, atoms, dec, decA, lostSig]
  · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = false := by simp; omega
    rw [top']
    cases lost <;> simp [boolT, atoms, dec, decA, top, lostSig]

theorem precision_fl (s : Int) (c : Nat) (e : Int) (digits : Term) (hd : DigitsArg c digits (ndig c))
    (P : Nat) (m : Mode) (b : Bool) (hc : P < ndig c) :
    «precision/5» (dec s c e) digits (.integer P) (.atom m.name) (boolT b) =
      .ok (.tuple #[decA (rndC P m s c e b), atoms (lostSig (b || decide (c % 10 ^ (ndig c - P) ≠ 0))),
        .integer P]) := by
  rw [«precision/5»]
  simp only [dec_keys_coef, dec_keys4, Lynx.Except.pure_eq_ok]
  rw [precision_digits c digits (ndig c) hd]
  have big' : (P : Int) < ndig c := by omega
  simp only [Lynx.Except.ok_bind, cmp_gt, big', decide_true, boolT_true]
  exact do_precision_fl s c P e m b hc

theorem ctxVal_put_ok (env : Environment) (E : List (Term × Term)) :
    ctxVal { env with pdict := Term.mapPut ctxKey (.map E) env.pdict } = .map E := by
  simp only [ctxVal, lookupCtx]
  rw [lookup_mapPut]
  simp only [Option.getD_some]

/-- The entries of a context map with precision `P`, rounding mode `m`, the
exponent limits `emax` and `emin`, the traps `TL` and the flags `F`. -/
structure CtxR (E : List (Term × Term)) (P : Nat) (m : Mode) (emax emin : Int) (TL : List String) (F : Term) :
    Prop where
  struct : Term.mapLookup E (.atom "__struct__") = some (.atom "Elixir.Decimal.Context")
  prec : Term.mapLookup E (.atom "precision") = some (.integer P)
  round : Term.mapLookup E (.atom "rounding") = some (.atom m.name)
  lemin : Term.mapLookup E (.atom "emin") = some (.integer emin)
  lemax : Term.mapLookup E (.atom "emax") = some (.integer emax)
  flags : Term.mapLookup E (.atom "flags") = some F
  trapsK : Term.mapLookup E (.atom "traps") = some (atoms TL)
  trapsOk : ∀ a, okSig a → a ∉ TL

section keys

variable {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int} {TL : List String} {F : Term}

theorem cr_struct (h : CtxR E P m emax emin TL F) :
    Term.getMapKeys [.atom "__struct__"] (.map E) = [.atom "Elixir.Decimal.Context"] :=
  gmk (by simp [List.mapM_cons, h.struct])

theorem cr_prec (h : CtxR E P m emax emin TL F) : Term.getMapKeys [.atom "precision"] (.map E) = [.integer P] :=
  gmk (by simp [List.mapM_cons, h.prec])

theorem cr_round (h : CtxR E P m emax emin TL F) : Term.getMapKeys [.atom "rounding"] (.map E) = [.atom m.name] :=
  gmk (by simp [List.mapM_cons, h.round])

theorem cr_emax (h : CtxR E P m emax emin TL F) : Term.getMapKeys [.atom "emax"] (.map E) = [.integer emax] :=
  gmk (by simp [List.mapM_cons, h.lemax])

theorem cr_emin (h : CtxR E P m emax emin TL F) : Term.getMapKeys [.atom "emin"] (.map E) = [.integer emin] :=
  gmk (by simp [List.mapM_cons, h.lemin])

theorem cr_flags (h : CtxR E P m emax emin TL F) :
    Term.getMapKeys [.atom "__struct__", .atom "flags", .atom "traps"] (.map E) =
      [.atom "Elixir.Decimal.Context", F, atoms TL] :=
  gmk (by simp [List.mapM_cons, h.struct, h.flags, h.trapsK])

theorem cr_etiny (h : CtxR E P m emax emin TL F) :
    Term.getMapKeys [.atom "__struct__", .atom "emin", .atom "precision"] (.map E) =
      [.atom "Elixir.Decimal.Context", .integer emin, .integer P] :=
  gmk (by simp [List.mapM_cons, h.struct, h.lemin, h.prec])

theorem cr_emax_emin (h : CtxR E P m emax emin TL F) :
    Term.getMapKeys [.atom "__struct__", .atom "emax", .atom "emin"] (.map E) =
      [.atom "Elixir.Decimal.Context", .integer emax, .integer emin] :=
  gmk (by simp [List.mapM_cons, h.struct, h.lemax, h.lemin])

theorem cr_struct_round (h : CtxR E P m emax emin TL F) :
    Term.getMapKeys [.atom "__struct__", .atom "rounding"] (.map E) =
      [.atom "Elixir.Decimal.Context", .atom m.name] :=
  gmk (by simp [List.mapM_cons, h.struct, h.round])

theorem cr_validate (h : CtxR E P m emax emin TL F) :
    Term.getMapKeys [.atom "__struct__", .atom "emax", .atom "emin", .atom "precision", .atom "rounding"]
      (.map E) = [.atom "Elixir.Decimal.Context", .integer emax, .integer emin, .integer P, .atom m.name] :=
  gmk (by simp [List.mapM_cons, h.struct, h.lemax, h.lemin, h.prec, h.round])

theorem CtxR.add (h : CtxR E P m emax emin TL F) : AddCtx E P m := ⟨cr_prec h, cr_round h⟩

end keys

theorem CtxR.put {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int} {TL : List String} {F : Term}
    (h : CtxR E P m emax emin TL F) (F' : Term) :
    CtxR (Term.mapPut (.atom "flags") F' E) P m emax emin TL F' where
  struct := by rw [lookup_flags_put]; simpa using h.struct
  prec := by rw [lookup_flags_put]; simpa using h.prec
  round := by rw [lookup_flags_put]; simpa using h.round
  lemin := by rw [lookup_flags_put]; simpa using h.lemin
  lemax := by rw [lookup_flags_put]; simpa using h.lemax
  flags := by rw [lookup_flags_put]; simp
  trapsK := by rw [lookup_flags_put]; simpa using h.trapsK
  trapsOk := h.trapsOk

/-- The default context, with its traps, is such a context. -/
theorem CtxOk.r {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F) :
    CtxR E P m 6144 (-6143) ["invalid_operation", "division_by_zero"] F :=
  ⟨h.struct, h.prec, h.round, h.emin, h.emax, h.flags, h.trapsK, by
    intro a ha; unfold okSig at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩

theorem validate_r {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int} {TL : List String} {F : Term}
    (h : CtxR E P m emax emin TL F) (hP : 1 ≤ P) (hle : emin ≤ emax) :
    Elixir.Decimal.Context.«validate!/1» (.map E) = .ok (.atom "ok") := by
  rw [Elixir.Decimal.Context.«validate!/1»]
  simp only [cr_validate h, isMember_mode, cmp_gt, cmp_le, Erlang.erlang.«is_integer/1», Term.true,
    Lynx.Except.andAlso_true, Lynx.Except.orElse_true]
  have : (0 : Int) < P := by omega
  have e1 : ∀ n : Int, Erlang.erlang.«==/2» (.integer n) (.atom "infinity") = .ok Term.false := by
    intro n
    simp only [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.fuel]
    simp [Term.compare, Term.Compare.compareStep]
  simp only [this, hle, decide_true, boolT_true, e1, Term.false, Term.true]
  rfl

theorem update_flags_r {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int} {TL : List String}
    {F : Term} (h : CtxR E P m emax emin TL F) (F' : Term) :
    Erlang.maps.«update/3» (.atom "flags") F' (.map E) = .ok (.map (Term.mapPut (.atom "flags") F' E)) := by
  have hf := h.flags
  simp only [Term.mapLookup] at hf
  have found : (E.find? fun entry => Term.equalExact (Term.fuel (.atom "flags") entry.1) (.atom "flags")
      entry.1).isSome = true := by
    revert hf; cases E.find? _ <;> simp
  simp only [Erlang.maps.«update/3», found, ite_true]

theorem record_signals_r (L G TL : List String) (hL : ∀ a ∈ L, okSig a) (hT : ∀ a, okSig a → a ∉ TL) :
    «record_signals/4» (atoms L) (atoms G) (atoms TL) (.atom "nil") =
      .ok (.tuple #[atoms (recF L G), .atom "nil"]) := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih =>
    have ha := hL a (by simp)
    have ih' := ih (if a ∈ G then G else a :: G) (fun b hb => hL b (by simp [hb]))
    rw [atoms_cons, «record_signals/4»]
    simp only [member_atoms, bind, Except.bind]
    have nt := hT a ha
    by_cases hg : a ∈ G
    · simp only [hg, ite_true] at ih' ⊢
      simp [nt, ih', recF, hg]
    · simp only [hg, ite_false] at ih' ⊢
      simp [nt, recF, hg]
      simpa using ih'

theorem ctx_set_reach_r (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int}
    {TL : List String} {F : Term} (h : CtxR E P m emax emin TL F) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (env : Environment) :
    Reach env (Elixir.Decimal.Context.«set/1» D (.map E)) (.atom "ok")
      { env with pdict := Term.mapPut ctxKey (.map E) env.pdict } := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) env
  simp only [Elixir.Decimal.Context.«set/1», cr_struct h, validate_r h hP hle, Result.ofExcept_ok, rok_bind]
  exact Reach.bind hw (Reach.ok _ _)

/-- Signals recorded in a context without flags leave them as the flags. -/
theorem handle_error_r (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int}
    {TL : List String} (h : CtxR E P m emax emin TL (atoms [])) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (a : String) (L : List String) (hL : okSigs (a :: L)) (R : Term) (env : Environment) :
    Reach env («handle_error/4» D (atoms (a :: L)) (.atom "nil") R (.map E)) (.tuple #[.atom "ok", R])
      { env with pdict := (Term.mapPut ctxKey
        (.map (Term.mapPut (.atom "flags") (atoms (recF (a :: L) [])) E)) env.pdict) } := by
  have rs := record_signals_r (a :: L) [] TL hL h.trapsOk
  rw [atoms_cons] at rs ⊢
  simp only [«handle_error/4», «do_handle_error/4», Erlang.erlang.«is_list/1», Result.guard_eq,
    Result.tryWith_ok, isMember_map, Result.ofExcept_ok, cr_flags h, rs, Term.true, Term.false,
    Term.atom.injEq, String.reduceEq, reduceCtorEq, imp_self, pure_bind, rok_bind]
  obtain ⟨b, G', hG'⟩ : ∃ b G', recF (a :: L) [] = b :: G' := by
    have : recF (a :: L) [] ≠ [] := by
      intro h0
      have mem : ∀ (L : List String) (G : List String) (x : String), x ∈ G → x ∈ recF L G := by
        intro L
        induction L with
        | nil => intro G x hx; exact hx
        | cons y L ih =>
          intro G x hx
          apply ih
          split
          · exact hx
          · exact List.mem_cons_of_mem _ hx
      have := mem L [a] a (by simp)
      simp [recF] at h0
      rw [h0] at this
      simp at this
    cases hr : recF (a :: L) [] with
    | nil => exact absurd hr this
    | cons b G' => exact ⟨b, G', rfl⟩
  rw [hG']
  have hn : Erlang.erlang.«=/=/2» (atoms (b :: G')) (atoms []) = .ok Term.true := by
    rw [atoms_cons, atoms_nil]
    simp only [Erlang.erlang.«=/=/2», Term.equalExact_eq_decide, Term.fuel]
    simp [Term.compareExact, Term.Compare.compareStep]
  simp only [hn, Result.ofExcept_ok, rok_bind, Erlang.erlang.«is_map/1», Result.tryWith_ok, Term.true,
    update_flags_r h, bind_assoc]
  exact Reach.bind (ctx_set_reach_r D (h.put (atoms (b :: G'))) hP hle env) (Reach.ok _ _)

theorem with_reach_r (env0 : Environment) (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode}
    {emax emin : Int} {TL : List String} {F : Term} (h : CtxR E P m emax emin TL F) (hP : 1 ≤ P)
    (hle : emin ≤ emax) (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = .map E → ∃ env', Reach env (D.call f #[]) v env') :
    ∃ env', Reach env0 (Elixir.Decimal.Context.«with/2» D (.map E) f) v env' := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) env0
  obtain ⟨env2, h2⟩ := hbody _ (ctxVal_put_ok env0 E)
  simp only [Elixir.Decimal.Context.«with/2», cr_struct h, hf, Result.ofExcept_ok, Term.true, rguard_true,
    validate_r h hP hle, rok_bind]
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
