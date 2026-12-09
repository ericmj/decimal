module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.AnyCtx4
public import DecimalLaws.Ctx5

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The signals `precision/5` gives when it rounds a coefficient of more than `P`
digits: Rounded, and Inexact too when a dropped digit or the sticky bit is
nonzero (`precision_fl`). Signals recorded in a context without flags leave
them as its flags (`handle_error_flags`).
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

theorem ctx_set_reach_ok (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term}
    (h : CtxOk E P m F) (hP : 1 ≤ P) (env : Environment) :
    Reach env (Elixir.Decimal.Context.«set/1» D (.map E)) (.atom "ok")
      { env with pdict := Term.mapPut ctxKey (.map E) env.pdict } := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) env
  simp only [Elixir.Decimal.Context.«set/1», ck_struct h, validate_any h hP, Result.ofExcept_ok, rok_bind]
  exact Reach.bind hw (Reach.ok _ _)

theorem ctxVal_put_ok (env : Environment) (E : List (Term × Term)) :
    ctxVal { env with pdict := Term.mapPut ctxKey (.map E) env.pdict } = .map E := by
  simp only [ctxVal, lookupCtx]
  rw [lookup_mapPut]
  simp only [Option.getD_some]

/-- Signals recorded in a context without flags leave them as the flags. -/
theorem handle_error_flags (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode}
    (h : CtxOk E P m (atoms [])) (hP : 1 ≤ P) (a : String) (L : List String) (hL : okSigs (a :: L)) (R : Term)
    (env : Environment) :
    Reach env («handle_error/4» D (atoms (a :: L)) (.atom "nil") R (.map E)) (.tuple #[.atom "ok", R])
      { env with pdict := (Term.mapPut ctxKey
        (.map (Term.mapPut (.atom "flags") (atoms (recF (a :: L) [])) E)) env.pdict) } := by
  have rs := record_signals_ok (a :: L) [] hL
  rw [atoms_cons] at rs ⊢
  simp only [«handle_error/4», «do_handle_error/4», Erlang.erlang.«is_list/1», Result.guard_eq,
    Result.tryWith_ok, isMember_map, Result.ofExcept_ok, ck_flags h, rs, Term.true, Term.false,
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
    update_flags_any h, bind_assoc]
  exact Reach.bind (ctx_set_reach_ok D (h.put (atoms (b :: G'))) hP env) (Reach.ok _ _)

end DecimalLaws
