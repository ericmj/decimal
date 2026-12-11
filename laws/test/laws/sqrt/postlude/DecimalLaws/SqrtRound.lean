module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import Elixir.Decimal.SqrtLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Common
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.Ctx
public import DecimalLaws.Pure
public import DecimalLaws.AnyCtx
public import DecimalLaws.AnyCode
public import DecimalLaws.AnyReach
public import DecimalLaws.SqrtSpecial
public import DecimalLaws.SqrtCtx
public import DecimalLaws.SqrtAnyCode
public import DecimalLaws.SqrtPrec

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`sqrt/1` returns the same decimal under every rounding mode. A context with
any precision `P`, rounding mode and emax `X`, and the default emin and traps
(`CtxOkX`), is validated and records signals as one with the default emax
does. Under it `sqrt_context/3` rounds half even and overflows to infinity
above emax, as it does under `:half_even`, so `sqrt/1` of a positive
representable decimal returns `sqrtValX` whatever the mode (`sqrt_reach_x`,
`sqrt_rounding`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SqrtLawsTest

/-- The entries of a context map with precision `P`, rounding mode `m`, flags
`F`, emax `X` and the default emin and traps. -/
structure CtxOkX (E : List (Term × Term)) (P : Nat) (m : Mode) (F : Term) (X : Int) : Prop where
  struct : Term.mapLookup E (.atom "__struct__") = some (.atom "Elixir.Decimal.Context")
  prec : Term.mapLookup E (.atom "precision") = some (.integer P)
  round : Term.mapLookup E (.atom "rounding") = some (.atom m.name)
  emin : Term.mapLookup E (.atom "emin") = some (.integer (-6143))
  emax : Term.mapLookup E (.atom "emax") = some (.integer X)
  flags : Term.mapLookup E (.atom "flags") = some F
  trapsK : Term.mapLookup E (.atom "traps") = some traps

section keys

variable {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int}

theorem ckx_struct (h : CtxOkX E P m F X) :
    Term.getMapKeys [.atom "__struct__"] (.map E) = [.atom "Elixir.Decimal.Context"] :=
  gmk (by simp [List.mapM_cons, h.struct])

theorem ckx_prec (h : CtxOkX E P m F X) : Term.getMapKeys [.atom "precision"] (.map E) = [.integer P] :=
  gmk (by simp [List.mapM_cons, h.prec])

theorem ckx_emax (h : CtxOkX E P m F X) : Term.getMapKeys [.atom "emax"] (.map E) = [.integer X] :=
  gmk (by simp [List.mapM_cons, h.emax])

theorem ckx_emin (h : CtxOkX E P m F X) : Term.getMapKeys [.atom "emin"] (.map E) = [.integer (-6143)] :=
  gmk (by simp [List.mapM_cons, h.emin])

theorem ckx_flags (h : CtxOkX E P m F X) :
    Term.getMapKeys [.atom "__struct__", .atom "flags", .atom "traps"] (.map E) =
      [.atom "Elixir.Decimal.Context", F, traps] :=
  gmk (by simp [List.mapM_cons, h.struct, h.flags, h.trapsK])

theorem ckx_struct_round (h : CtxOkX E P m F X) :
    Term.getMapKeys [.atom "__struct__", .atom "rounding"] (.map E) =
      [.atom "Elixir.Decimal.Context", .atom m.name] :=
  gmk (by simp [List.mapM_cons, h.struct, h.round])

theorem ckx_validate (h : CtxOkX E P m F X) :
    Term.getMapKeys [.atom "__struct__", .atom "emax", .atom "emin", .atom "precision", .atom "rounding"]
      (.map E) = [.atom "Elixir.Decimal.Context", .integer X, .integer (-6143), .integer P, .atom m.name] :=
  gmk (by simp [List.mapM_cons, h.struct, h.emax, h.emin, h.prec, h.round])

end keys

theorem CtxOkX.put {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int} (h : CtxOkX E P m F X)
    (F' : Term) : CtxOkX (Term.mapPut (.atom "flags") F' E) P m F' X where
  struct := by rw [lookup_flags_put]; simpa using h.struct
  prec := by rw [lookup_flags_put]; simpa using h.prec
  round := by rw [lookup_flags_put]; simpa using h.round
  emin := by rw [lookup_flags_put]; simpa using h.emin
  emax := by rw [lookup_flags_put]; simpa using h.emax
  flags := by rw [lookup_flags_put]; simp
  trapsK := by rw [lookup_flags_put]; simpa using h.trapsK

/-- The context with its rounding replaced by `:half_even`. -/
theorem CtxOkX.half_even {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int}
    (h : CtxOkX E P m F X) : CtxOkX (Term.mapPut (.atom "rounding") (.atom "half_even") E) P .half_even F X where
  struct := by rw [lookup_rounding_put]; simpa using h.struct
  prec := by rw [lookup_rounding_put]; simpa using h.prec
  round := by rw [lookup_rounding_put]; simp [Mode.name]
  emin := by rw [lookup_rounding_put]; simpa using h.emin
  emax := by rw [lookup_rounding_put]; simpa using h.emax
  flags := by rw [lookup_rounding_put]; simpa using h.flags
  trapsK := by rw [lookup_rounding_put]; simpa using h.trapsK

theorem validate_x {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int} (h : CtxOkX E P m F X)
    (hP : 1 ≤ P) (hX : -6143 ≤ X) : Elixir.Decimal.Context.«validate!/1» (.map E) = .ok (.atom "ok") := by
  rw [Elixir.Decimal.Context.«validate!/1»]
  simp only [ckx_validate h, isMember_mode, cmp_gt, cmp_le, Erlang.erlang.«is_integer/1», Term.true,
    Lynx.Except.andAlso_true, Lynx.Except.orElse_true]
  have : (0 : Int) < P := by omega
  have e1 : ∀ n : Int, Erlang.erlang.«==/2» (.integer n) (.atom "infinity") = .ok Term.false := by
    intro n
    simp only [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.fuel]
    simp [Term.compare, Term.Compare.compareStep]
  simp only [this, hX, decide_true, boolT_true, e1, Term.false, Term.true]
  rfl

theorem ctx_set_reach_x (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int}
    (h : CtxOkX E P m F X) (hP : 1 ≤ P) (hX : -6143 ≤ X) (env : Environment) :
    ∃ env', Reach env (Elixir.Decimal.Context.«set/1» D (.map E)) (.atom "ok") env' := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) env
  refine ⟨{ env with pdict := Term.mapPut ctxKey (.map E) env.pdict }, ?_⟩
  simp only [Elixir.Decimal.Context.«set/1», ckx_struct h, validate_x h hP hX, Result.ofExcept_ok, rok_bind]
  exact Reach.bind hw (Reach.ok _ _)

theorem update_flags_x {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int} (h : CtxOkX E P m F X)
    (F' : Term) :
    Erlang.maps.«update/3» (.atom "flags") F' (.map E) = .ok (.map (Term.mapPut (.atom "flags") F' E)) := by
  have hf := h.flags
  simp only [Term.mapLookup] at hf
  have found : (E.find? fun entry => Term.equalExact (Term.fuel (.atom "flags") entry.1) (.atom "flags")
      entry.1).isSome = true := by
    revert hf; cases E.find? _ <;> simp
  simp only [Erlang.maps.«update/3», found, ite_true]

theorem update_rounding_x {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int}
    (h : CtxOkX E P m F X) :
    Erlang.maps.«update/3» (.atom "rounding") (.atom "half_even") (.map E) =
      .ok (.map (Term.mapPut (.atom "rounding") (.atom "half_even") E)) := by
  have hr := h.round
  simp only [Term.mapLookup] at hr
  have found : (E.find? fun entry => Term.equalExact (Term.fuel (.atom "rounding") entry.1) (.atom "rounding")
      entry.1).isSome = true := by
    revert hr; cases E.find? _ <;> simp
  simp only [Erlang.maps.«update/3», found, ite_true]

theorem handle_error_reach_x (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {G : List String}
    {X : Int} (h : CtxOkX E P m (atoms G) X) (hP : 1 ≤ P) (hX : -6143 ≤ X) (L : List String)
    (hL : ∀ a ∈ L, okSig a) (R : Term) (env : Environment) :
    ∃ env', Reach env («handle_error/4» D (atoms L) (.atom "nil") R (.map E)) (.tuple #[.atom "ok", R]) env' := by
  cases L with
  | nil => exact ⟨env, Reach.ok _ _⟩
  | cons a L =>
    have rs := record_signals_ok (a :: L) G hL
    rw [atoms_cons] at rs ⊢
    simp only [«handle_error/4», «do_handle_error/4», Erlang.erlang.«is_list/1», Result.guard_eq,
      Result.tryWith_ok, isMember_map, Result.ofExcept_ok, ckx_flags h, rs, Term.true, Term.false,
      Term.atom.injEq, String.reduceEq, reduceCtorEq, imp_self, pure_bind, rok_bind]
    rcases ne_exact_cases (atoms (recF (a :: L) G)) (atoms G) with hn | hn
    · simp only [hn, Result.ofExcept_ok, rok_bind, Term.false]
      exact ⟨env, Reach.ok _ _⟩
    · simp only [hn, Result.ofExcept_ok, rok_bind, Erlang.erlang.«is_map/1», Result.tryWith_ok, Term.true,
        update_flags_x h, bind_assoc]
      obtain ⟨env', hs⟩ := ctx_set_reach_x D (h.put (atoms (recF (a :: L) G))) hP hX env
      exact ⟨env', Reach.bind hs (Reach.ok _ _)⟩

/-- `Context.with/2` from any environment puts the context in the process
dictionary, runs the function with it there and returns what the function
returns. -/
theorem with_reach_x (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {X : Int}
    (h : CtxOkX E P m .nil X) (hP : 1 ≤ P) (hX : -6143 ≤ X) (f : Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = .map E → ∃ env', Reach env (D.call f #[]) v env') (env0 : Environment) :
    ∃ env', Reach env0 (Elixir.Decimal.Context.«with/2» D (.map E) f) v env' := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) env0
  obtain ⟨env2, h2⟩ := hbody _ (ctxVal_put env0 (.map E) (by simp))
  simp only [Elixir.Decimal.Context.«with/2», ckx_struct h, hf, Result.ofExcept_ok, Term.true, rguard_true,
    validate_x h hP hX, rok_bind]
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

/-- The positive infinity an overflow rounds to. -/
def infT : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "exp", .integer 0), (.atom "sign", .integer 1),
    (.atom "coef", .atom "inf")]

theorem exponent_limits_x_keep {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int}
    (h : CtxOkX E P m F X) (s : Int) (q : Nat) (e : Int) (dg : Nat) (u b : Term) (q0 : q ≠ 0)
    (lo : -6143 < e + dg - 1) (hi : e + dg - 1 ≤ X) :
    «exponent_limits/5» (dec s q e) (.integer dg) (.map E) u b = .ok (.tuple #[dec s q e, atoms []]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ckx_struct h,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ckx_emax h,
    ckx_emin h, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  have n1 : ¬ X < e + dg - 1 := by omega
  have n2 : ¬ e + dg - 1 < (-6143 : Int) := by omega
  have n3 : ¬ e + dg - 1 = (-6143 : Int) := by omega
  split
  · rename_i heq; simp at heq; omega
  · simp [n1, n2, n3, boolT, atoms]

theorem exponent_limits_x_over {E : List (Term × Term)} {P : Nat} {F : Term} {X : Int}
    (h : CtxOkX E P .half_even F X) (q : Nat) (e : Int) (dg : Nat) (u b : Term) (q0 : q ≠ 0)
    (hi : X < e + dg - 1) :
    «exponent_limits/5» (dec 1 q e) (.integer dg) (.map E) u b =
      .ok (.tuple #[infT, atoms ["overflow", "inexact", "rounded"]]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ckx_struct h,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ckx_emax h,
    ckx_emin h, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  split
  · rename_i heq; simp at heq; omega
  · simp [hi, boolT, atoms, «overflow_result/2», dec_keys_sign, ckx_struct_round h, «overflow_to_infinity?/2»,
      Lynx.Except.guard_ok, Term.isMember, atom_equalExact, Mode.name, infT]

theorem merge_x (PS ES : List String) (hPS : PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"])
    (hES : ES = [] ∨ ES = ["overflow", "inexact", "rounded"]) :
    ∃ S, okSigs S ∧ «merge_signals/3» Term.nil (atoms PS) (atoms ES) = .ok (atoms S) := by
  have hp : okSigs PS := by rcases hPS with rfl | rfl | rfl <;> simp [okSigs, okSig]
  rcases hES with rfl | rfl
  · rcases hPS with rfl | rfl | rfl
    · exact ⟨[], by simp [okSigs], by simp [«merge_signals/3»]⟩
    · exact ⟨_, by simp [okSigs, okSig], merge_prec _ (Or.inl rfl)⟩
    · exact ⟨_, by simp [okSigs, okSig], merge_prec _ (Or.inr rfl)⟩
  · refine ⟨recF ["overflow", "inexact", "rounded"] (recF PS []), recF_ok _ _ (by simp [okSigs, okSig])
      (recF_ok _ _ hp (by simp [okSigs])), ?_⟩
    rw [atoms_cons, «merge_signals/3»]
    · simp only [reduceCtorEq, imp_self, forall_const, Lynx.Except.ok_bind]
      rw [show (Term.nil : Term) = atoms [] from rfl, put_uniq_atoms, Lynx.Except.ok_bind, ← atoms_cons,
        put_uniq_atoms]
    all_goals (intro _ h; cases h)

/-- `sqrt_context/3` rounds as `precision/5` does with `:half_even`, keeps the
result within the exponent limits of the context with `:half_even` and hands
the merged signals to `handle_error/4` with the caller's context. -/
theorem sqrt_ctx_x (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} {X : Int}
    (h : CtxOkX E P m F X) (c : Nat) (e : Int) (b : Bool) (R0 R1 : Term) (PS ES S : List String) (dg : Nat)
    (hp : «precision/5» (dec 1 c e) (.atom "nil") (.integer P) (.atom "half_even") (boolT b) =
      .ok (.tuple #[R0, atoms PS, .integer dg]))
    (hx : «exponent_limits/5» R0 (.integer dg) (.map (Term.mapPut (.atom "rounding") (.atom "half_even") E))
      (dec 1 c e) (boolT b) = .ok (.tuple #[R1, atoms ES]))
    (hm : «merge_signals/3» Term.nil (atoms PS) (atoms ES) = .ok (atoms S)) :
    ∃ k : Term → Result Term, (∀ R, k (.tuple #[.atom "ok", R]) = .ok R) ∧
      «sqrt_context/3» D (dec 1 c e) (boolT b) (.map E) =
        («handle_error/4» D (atoms S) (.atom "nil") R1 (.map E) >>= k) := by
  refine ⟨?k, ?hk, ?eq⟩
  case eq =>
    simp only [«sqrt_context/3», ckx_prec h, Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind,
      is_map_any, Result.ofExcept_ok, Term.true, rguard_true, update_rounding_x h, hx, hm]
    rfl
  case hk => intro R; rfl

/-- The adjusted exponent `exponent_limits/5` checks of the root `sqrt/1`
rounds to in a context of precision `P`. -/
def sqrtAdj (P c : Nat) (e : Int) : Int :=
  if (sqrtPreP P c e).2.2 = true ∨ P < ndig (sqrtPreP P c e).1 then
    (rndC P .half_even 1 (sqrtPreP P c e).1 (sqrtPreP P c e).2.1 (sqrtPreP P c e).2.2).2.2 + P - 1
  else (sqrtPreP P c e).2.1 + ndig (sqrtPreP P c e).1 - 1

/-- The decimal `sqrt/1` returns for `c * 10 ^ e` in a context of precision `P`
and emax `X`: `sqrtVal`, or infinity above emax. -/
def sqrtValX (P : Nat) (X : Int) (c : Nat) (e : Int) : Term :=
  if X < sqrtAdj P c e then infT else sqrtVal P c e

/-- From a context of precision `P`, any rounding mode and emax `X` without
flags, `sqrt/1` returns `sqrtValX`. -/
theorem sqrt_reach_x (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)} {P : Nat}
    {m : Mode} {X : Int} (h : CtxOkX E P m .nil X) (hP : 1 ≤ P) (hX : -6143 ≤ X) (c : Nat) (e : Int)
    (c0 : 1 ≤ c) (hc : c < 10 ^ 34) (lo : -6176 ≤ e) (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env', Reach env («sqrt/1» D (dec 1 c e)) (sqrtValX P X c e) env' := by
  obtain ⟨body, hb, hbody⟩ := sqrt_code_any D D' hD c e c0
  obtain ⟨r1, r2⟩ := sqrtP_range P c e c0
  obtain ⟨fT, fF⟩ := sqrtP_facts P c e c0 hc
  rw [hb, ctx_get_bind]
  apply Exists.imp (fun _ hr => Reach.get hr)
  rw [henv, hbody _ P (ckx_prec h) (Nat.le_trans (Nat.one_le_pow _ _ (by omega)) r1) r2]
  unfold sqrtValX sqrtAdj sqrtVal
  generalize sqrtPreP P c e = pre at fT fF ⊢
  obtain ⟨C, E0, st⟩ := pre
  dsimp only at fT fF ⊢
  have he := h.half_even
  have fin : ∀ (b : Bool) (R0 R1 : Term) (PS ES : List String) (dg : Nat),
      (PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) →
      (ES = [] ∨ ES = ["overflow", "inexact", "rounded"]) →
      «precision/5» (dec 1 C E0) (.atom "nil") (.integer P) (.atom "half_even") (boolT b) =
        .ok (.tuple #[R0, atoms PS, .integer dg]) →
      «exponent_limits/5» R0 (.integer dg) (.map (Term.mapPut (.atom "rounding") (.atom "half_even") E))
        (dec 1 C E0) (boolT b) = .ok (.tuple #[R1, atoms ES]) →
      ∃ env', Reach env («sqrt_context/3» D' (dec 1 C E0) (boolT b) (.map E)) R1 env' := by
    intro b R0 R1 PS ES dg hPS hES hp hx
    obtain ⟨S, hS, hm⟩ := merge_x PS ES hPS hES
    obtain ⟨k, hk, eq⟩ := sqrt_ctx_x D' h C E0 b R0 R1 PS ES S dg hp hx hm
    obtain ⟨env', hr⟩ := handle_error_reach_x D' (G := []) h hP hX S hS R1 env
    rw [eq]
    exact ⟨env', Reach.bind hr (by rw [hk]; exact Reach.ok _ _)⟩
  have rnd : ∀ b : Bool, P < ndig C → (∀ PS, (PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) →
      «precision/5» (dec 1 C E0) (.atom "nil") (.integer P) (.atom "half_even") (boolT b) =
        .ok (.tuple #[decA (rndC P .half_even 1 C E0 b), atoms PS, .integer P]) →
      -6143 < (rndC P .half_even 1 C E0 b).2.2 + P - 1 →
      ∃ env', Reach env («sqrt_context/3» D' (dec 1 C E0) (boolT b) (.map E))
        (if X < (rndC P .half_even 1 C E0 b).2.2 + P - 1 then infT else decA (rndC P .half_even 1 C E0 b)) env') := by
    intro b hC PS hPS hp n1
    obtain ⟨s1, q0, -, -⟩ := rndC_digits P .half_even 1 C E0 b hP hC
    by_cases over : X < (rndC P .half_even 1 C E0 b).2.2 + P - 1
    · rw [ite_t over]
      apply fin b _ _ PS _ P (by rcases hPS with h | h <;> simp [h]) (Or.inr rfl) hp
      simp only [decA, s1]
      exact exponent_limits_x_over he _ _ P _ _ q0 over
    · rw [ite_f over]
      apply fin b _ _ PS [] P (by rcases hPS with h | h <;> simp [h]) (Or.inl rfl) hp
      exact exponent_limits_x_keep he _ _ _ P _ _ q0 n1 (by omega)
  cases st
  · obtain ⟨hE, C1, n18, -⟩ := fF rfl
    subst hE
    by_cases big : P < ndig C
    · rw [ite_t (Or.inr big), ite_t (Or.inr big)]
      obtain ⟨PS, hPS, hp⟩ := precision_any 1 C (e / 2) (.atom "nil") (Or.inl ⟨rfl, rfl⟩) P .half_even false big
      obtain ⟨-, -, -, hx⟩ := rndC_digits P .half_even 1 C (e / 2) false hP big
      exact rnd false big PS hPS hp (by rcases hx with hx | ⟨-, -, hx⟩ <;> rw [hx] <;> omega)
    · have nb : ¬ (false = true ∨ P < ndig C) := by simp; omega
      rw [ite_f nb, ite_f nb]
      have := ndig_pos C
      have hp := precision_keep 1 C (e / 2) P (.atom "half_even") (by omega)
      by_cases over : X < e / 2 + ndig C - 1
      · rw [ite_t over]
        exact fin false _ _ [] _ _ (Or.inl rfl) (Or.inr rfl) hp
          (exponent_limits_x_over he _ _ _ _ _ (by omega) over)
      · rw [ite_f over]
        exact fin false _ _ [] [] _ (Or.inl rfl) (Or.inl rfl) hp
          (exponent_limits_x_keep he _ _ _ _ _ _ (by omega) (by omega) (by omega))
  · obtain ⟨nd, l1, l2, -⟩ := fT rfl
    rw [ite_t (Or.inl rfl), ite_t (Or.inl rfl)]
    obtain ⟨-, -, -, hx⟩ := rndC_digits P .half_even 1 C E0 true hP (by omega)
    exact rnd true (by omega) _ (Or.inr rfl) (precision_sticky 1 C E0 P .half_even (by omega))
      (by rcases hx with hx | ⟨-, -, hx⟩ <;> rw [hx, nd] <;> push_cast <;> omega)

/-- Two `Context.with/2` runs, under contexts with the same precision and emax,
whose functions return the same decimal, compare equal. -/
theorem with_seq2 (D : Dispatcher) {E1 E2 : List (Term × Term)} {P : Nat} {m1 m2 : Mode} {X : Int}
    (h1 : CtxOkX E1 P m1 .nil X) (h2 : CtxOkX E2 P m2 .nil X) (hP : 1 ≤ P) (hX : -6143 ≤ X) (f1 f2 : Term)
    (hf1 : Erlang.erlang.«is_function/2» f1 (.integer 0) = .ok Term.true)
    (hf2 : Erlang.erlang.«is_function/2» f2 (.integer 0) = .ok Term.true) (v : Term)
    (hb1 : ∀ env, ctxVal env = .map E1 → ∃ env', Reach env (D.call f1 #[]) v env')
    (hb2 : ∀ env, ctxVal env = .map E2 → ∃ env', Reach env (D.call f2 #[]) v env') :
    Lynx.sequential (Elixir.Decimal.Context.«with/2» D (.map E1) f1 >>= fun a =>
      Elixir.Decimal.Context.«with/2» D (.map E2) f2 >>= fun b =>
        Result.ofExcept (Erlang.erlang.«==/2» a b)) = .ok Term.true := by
  obtain ⟨env1, r1⟩ := with_reach_x D h1 hP hX f1 hf1 v hb1 {}
  obtain ⟨env2, r2⟩ := with_reach_x D h2 hP hX f2 hf2 v hb2 env1
  apply seq_reach (env' := env2)
  refine Reach.bind r1 (Reach.bind r2 ?_)
  rw [eq_self_true]
  exact Reach.ok _ _

theorem sqrt_rounding (x p emax mode : Term)
    (requires : «sqrt_rounding:requires/4» x p emax mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_rounding:ensures/4» Erlang.program.fun_table depth x p emax mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«sqrt_rounding:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨⟨⟨rx, h1⟩, h2⟩, hint⟩, hpos⟩, hxint⟩, hxge⟩, hmode⟩ := requires
  obtain ⟨s, c, e, -, hc, lo, hi, rfl⟩ := representable_spec rx
  simp only [Erlang.erlang.«element/2»] at h1 h2
  have s1 : s = 1 := by
    by_cases h : s = 1
    · exact h
    · simp [h] at h1
  have c0 : c ≠ 0 := by intro h; subst h; simp at h2
  subst s1
  obtain ⟨P, hP, rfl⟩ := int_pos_nat hint hpos
  obtain ⟨X, rfl⟩ := is_integer_spec hxint
  have hX : -6143 ≤ X := by
    simp only [cmp_ge] at hxge
    by_cases q : -6143 ≤ X
    · exact q
    · simp [q, boolT] at hxge
  obtain ⟨m, rfl⟩ := mode_spec (by simpa using hmode)
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «sqrt_rounding:ensures/4», pure_bind]
  apply with_seq2 (P := P) (X := X) (v := sqrtValX P X c e) (m1 := m) (m2 := .half_even)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · exact hX
  · rfl
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-sqrt_rounding:ensures/4-fun-1-/0».call,
      «-sqrt_rounding:ensures/4-fun-1-/1», decimal_tuple, ofExcept_ok_bind]
    exact sqrt_reach_x _ _ (ofTable_inner Erlang.program.fun_table n)
      (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP hX c e (by omega) hc lo env henv
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-sqrt_rounding:ensures/4-fun-0-/0».call,
      «-sqrt_rounding:ensures/4-fun-0-/1», decimal_tuple, ofExcept_ok_bind]
    exact sqrt_reach_x (m := .half_even) _ _ (ofTable_inner Erlang.program.fun_table n)
      (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP hX c e (by omega) hc lo env henv

end DecimalLaws
