module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.Ctx
public import DecimalLaws.Pure
public import DecimalLaws.AnyCode

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`sqrt_context/3` under a context with any precision `P` and rounding mode
rounds half even whatever that mode: a coefficient of more than `P` digits is
rounded as `precision/5` does with `:half_even` (`sqrt_ctx_rnd`), with
`:inexact` and `:rounded` when a sticky bit is set (`sqrt_ctx_sticky`), and a
coefficient of at most `P` digits without a sticky bit comes back as is
(`sqrt_ctx_keep`), whenever the result's adjusted exponent is above emin and
at most emax. The signals go to `handle_error/4` with the caller's context.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem lookup_rounding_put (E : List (Term × Term)) (a : String) :
    Term.mapLookup (Term.mapPut (.atom "rounding") (.atom "half_even") E) (.atom a) =
      if a = "rounding" then some (.atom "half_even") else Term.mapLookup E (.atom a) := by
  rw [Term.mapLookup_mapPut]
  by_cases h : a = "rounding"
  · subst h; simp
  · simp [Term.compareExact_atoms, h]

/-- The context with its rounding replaced by `:half_even`. -/
theorem CtxOk.half_even {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F) :
    CtxOk (Term.mapPut (.atom "rounding") (.atom "half_even") E) P .half_even F where
  struct := by rw [lookup_rounding_put]; simpa using h.struct
  prec := by rw [lookup_rounding_put]; simpa using h.prec
  round := by rw [lookup_rounding_put]; simp [Mode.name]
  emin := by rw [lookup_rounding_put]; simpa using h.emin
  emax := by rw [lookup_rounding_put]; simpa using h.emax
  flags := by rw [lookup_rounding_put]; simpa using h.flags
  trapsK := by rw [lookup_rounding_put]; simpa using h.trapsK

theorem update_rounding_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F) :
    Erlang.maps.«update/3» (.atom "rounding") (.atom "half_even") (.map E) =
      .ok (.map (Term.mapPut (.atom "rounding") (.atom "half_even") E)) := by
  have hr := h.round
  simp only [Term.mapLookup] at hr
  have found : (E.find? fun entry => Term.equalExact (Term.fuel (.atom "rounding") entry.1) (.atom "rounding")
      entry.1).isSome = true := by
    revert hr; cases E.find? _ <;> simp
  simp only [Erlang.maps.«update/3», found, ite_true]

theorem is_map_any (E : List (Term × Term)) : Erlang.erlang.«is_map/1» (.map E) = .ok Term.true := id rfl

/-- `exponent_limits/5` keeps a nonzero result of `dg` digits whose adjusted
exponent is above emin and at most emax. -/
theorem exponent_limits_dg {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F)
    (s : Int) (q : Nat) (e : Int) (dg : Nat) (u b : Term) (q0 : q ≠ 0) (lo : -6143 < e + dg - 1)
    (hi : e + dg - 1 ≤ 6144) :
    «exponent_limits/5» (dec s q e) (.integer dg) (.map E) u b = .ok (.tuple #[dec s q e, atoms []]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ck_struct h,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ck_emax h,
    ck_emin h, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  have n1 : ¬ (6144 : Int) < e + dg - 1 := by omega
  have n2 : ¬ e + dg - 1 < (-6143 : Int) := by omega
  have n3 : ¬ e + dg - 1 = (-6143 : Int) := by omega
  split
  · rename_i heq; simp at heq; omega
  · simp [n1, n2, n3, boolT, atoms]

/-- `precision/5` leaves a coefficient of at most `P` digits without a sticky
bit as is. -/
theorem precision_keep (s : Int) (c : Nat) (e : Int) (P : Nat) (r : Term) (hc : ndig c ≤ P) :
    «precision/5» (dec s c e) (.atom "nil") (.integer P) r (boolT false) =
      .ok (.tuple #[dec s c e, .nil, .integer (ndig c)]) := by
  rw [«precision/5»]
  simp only [dec_keys_coef, dec_keys4, Lynx.Except.pure_eq_ok]
  rw [precision_digits c (.atom "nil") (ndig c) (Or.inl ⟨rfl, rfl⟩)]
  have big : ¬ (P : Int) < ndig c := by omega
  simp only [Lynx.Except.ok_bind, cmp_gt, big, decide_false, boolT_false]
  simp [boolT, Lynx.Except.guard_ok, atom_equalExact]
  rfl

theorem do_precision_sticky (s : Int) (c P : Nat) (e : Int) (m : Mode) (hc : P < ndig c) :
    «do_precision/7» (.integer s) (.integer c) (.integer (ndig c)) (.integer e) (.integer P)
      (.atom m.name) (boolT true) = .ok (.tuple #[decA (rndC P m s c e true), atoms ["inexact", "rounded"],
        .integer P]) := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, ndig c - P = d := ⟨_, rfl⟩
  have d1 : 1 ≤ d := by omega
  have sd := split_eqA c d d1 true
  rw [«do_precision/7»]
  simp only [min_int, Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind,
    show min (ndig c : Int) P = P by omega, show (ndig c : Int) - P = (d : Int) by omega, sd,
    increment_any, isMember_bool, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool, pow10_nat, Bool.true_or,
    Bool.or_true]
  unfold rndC qC
  rw [hd]
  simp only [Bool.true_or]
  generalize incC m s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1)) true = inc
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
    simp [boolT, atoms, dec, decA]
  · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = false := by simp; omega
    rw [top']
    simp [boolT, atoms, dec, decA, top]

theorem precision_sticky (s : Int) (c : Nat) (e : Int) (P : Nat) (m : Mode) (hc : P < ndig c) :
    «precision/5» (dec s c e) (.atom "nil") (.integer P) (.atom m.name) (boolT true) =
      .ok (.tuple #[decA (rndC P m s c e true), atoms ["inexact", "rounded"], .integer P]) := by
  rw [«precision/5»]
  simp only [dec_keys_coef, dec_keys4, Lynx.Except.pure_eq_ok]
  rw [precision_digits c (.atom "nil") (ndig c) (Or.inl ⟨rfl, rfl⟩)]
  have big' : (P : Int) < ndig c := by omega
  simp only [Lynx.Except.ok_bind, cmp_gt, big', decide_true, boolT_true]
  exact do_precision_sticky s c P e m hc

theorem merge_prec (PS : List String) (hPS : PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) :
    «merge_signals/3» Term.nil (atoms PS) (atoms []) = .ok (atoms PS.reverse) := by
  rcases hPS with rfl | rfl <;>
    simp [«merge_signals/3», Lynx.Except.guard_ok, eq_cons_nil, Erlang.lists.«reverse/1», atoms]

/-- `sqrt_context/3` on a coefficient of more than `P` digits rounds it half
even and hands its signals to `handle_error/4`. -/
theorem sqrt_ctx_rnd (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term}
    (h : CtxOk E P m F) (hP : 1 ≤ P) (c : Nat) (e : Int) (b : Bool) (hc : P < ndig c)
    (n1 : -6143 < (rndC P .half_even 1 c e b).2.2 + P - 1) (n2 : (rndC P .half_even 1 c e b).2.2 + P - 1 ≤ 6144) :
    ∃ PS : List String, (PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) ∧
      (b = true → PS = ["inexact", "rounded"]) ∧
      ∃ k : Term → Result Term, (∀ R, k (.tuple #[.atom "ok", R]) = .ok R) ∧
        «sqrt_context/3» D (dec 1 c e) (boolT b) (.map E) =
          («handle_error/4» D (atoms PS.reverse) (.atom "nil") (decA (rndC P .half_even 1 c e b)) (.map E) >>=
            k) := by
  obtain ⟨-, q0, -, -⟩ := rndC_digits P .half_even 1 c e b hP hc
  have hx := exponent_limits_dg h.half_even (rndC P .half_even 1 c e b).1 (rndC P .half_even 1 c e b).2.1
    (rndC P .half_even 1 c e b).2.2 P (dec 1 c e) (boolT b) q0 n1 n2
  have main : ∀ PS : List String, (PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) →
      «precision/5» (dec 1 c e) (.atom "nil") (.integer P) (.atom "half_even") (boolT b) =
        .ok (.tuple #[decA (rndC P .half_even 1 c e b), atoms PS, .integer P]) →
      ∃ k : Term → Result Term, (∀ R, k (.tuple #[.atom "ok", R]) = .ok R) ∧
        «sqrt_context/3» D (dec 1 c e) (boolT b) (.map E) =
          («handle_error/4» D (atoms PS.reverse) (.atom "nil") (decA (rndC P .half_even 1 c e b)) (.map E) >>=
            k) := by
    intro PS hPS hp
    refine ⟨?k, ?hk, ?eq⟩
    case eq =>
      simp only [«sqrt_context/3», ck_prec h, Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind,
        is_map_any, Result.ofExcept_ok, Term.true, rguard_true, update_rounding_any h, decA, hx, merge_prec PS hPS]
      rfl
    case hk => intro R; rfl
  cases b
  · obtain ⟨PS, hPS, hp⟩ := precision_any 1 c e (.atom "nil") (Or.inl ⟨rfl, rfl⟩) P .half_even false hc
    exact ⟨PS, hPS, fun h => absurd h Bool.false_ne_true, main PS hPS hp⟩
  · exact ⟨_, Or.inr rfl, fun _ => rfl, main _ (Or.inr rfl) (precision_sticky 1 c e P .half_even hc)⟩

/-- `sqrt_context/3` returns a coefficient of at most `P` digits without a
sticky bit as is. -/
theorem sqrt_ctx_keep (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term}
    (h : CtxOk E P m F) (c : Nat) (e : Int) (c0 : c ≠ 0) (hc : ndig c ≤ P) (n1 : -6143 < e + ndig c - 1)
    (n2 : e + ndig c - 1 ≤ 6144) :
    «sqrt_context/3» D (dec 1 c e) (boolT false) (.map E) = .ok (dec 1 c e) := by
  have hx := exponent_limits_dg h.half_even 1 c e (ndig c) (dec 1 c e) (boolT false) c0 n1 n2
  have hm : «merge_signals/3» Term.nil Term.nil (atoms []) = .ok Term.nil := by simp [«merge_signals/3»]
  simp only [«sqrt_context/3», ck_prec h, Result.pure_eq_ok, rok_bind, precision_keep 1 c e P _ hc,
    ofExcept_ok_bind, is_map_any, Result.ofExcept_ok, Term.true, rguard_true, update_rounding_any h, hx, hm]
  rfl

end DecimalLaws
