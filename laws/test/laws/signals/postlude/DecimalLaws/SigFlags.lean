module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.AnyCtx4
public import DecimalLaws.Ctx5

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The flags the default context records when it rounds: `precision/5` signals
Rounded when it drops digits, and Inexact too when a dropped digit or the
sticky bit is nonzero (`precision_fl`), and `context/4` on a nonzero value
whose adjusted exponent is at least emin records exactly those in the flags of
a context that had none (`ctx4_flags`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The signals `do_precision/7` returns, from whether it lost anything. -/
def lostSig (l : Bool) : List String := if l then ["inexact", "rounded"] else ["rounded"]

/-- The flags `context/4` leaves in a context without flags, for a coefficient
`c` and sticky bit `b`. -/
def flagsC (c : Nat) (b : Bool) : List String :=
  if 34 < ndig c then lostSig (b || decide (c % 10 ^ (ndig c - 34) ≠ 0)) else []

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

/-- The signals `merge_signals/3` gives for the signals of a rounding and none
from the exponent limits, which recorded in no flags are the flags `lostSig`
lists. -/
theorem merge_lost (l : Bool) :
    «merge_signals/3» Term.nil (atoms (lostSig l)) (atoms []) =
      .ok (atoms (if l then ["rounded", "inexact"] else ["rounded"])) := by
  cases l <;> simp [lostSig, «merge_signals/3», Lynx.Except.guard_ok, eq_cons_nil, Erlang.lists.«reverse/1», atoms]

theorem recF_lost (l : Bool) : recF (if l then ["rounded", "inexact"] else ["rounded"]) [] = lostSig l := by
  cases l <;> rfl

theorem okSigs_merged (l : Bool) : okSigs (if l then ["rounded", "inexact"] else ["rounded"]) := by
  cases l <;> simp [okSigs, okSig]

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

/-- `context/4` of the default precision and rounding on a nonzero value whose
adjusted exponent is at least emin, under a context without flags, leaves the
flags `flagsC`. -/
theorem ctx4_flags (D : Dispatcher) {E : List (Term × Term)} (h : CtxOk E 34 .half_up (atoms []))
    (s : Int) (c : Nat) (e : Int) (b : Bool) (c0 : c ≠ 0) (hb : b = true → 34 < ndig c)
    (hadj : -6143 ≤ e + ndig c - 1)
    (n2 : (rndCtx 34 .half_up s c e b).2.2 + ndig (rndCtx 34 .half_up s c e b).2.1 - 1 ≤ 6144)
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ v env' E', Reach env («context/4» D (dec s c e) .nil (boolT b) (.map E)) v env' ∧
      ctxVal env' = .map E' ∧ CtxOk E' 34 .half_up (atoms (flagsC c b)) := by
  by_cases big : 34 < ndig c
  · have r : rndCtx 34 .half_up s c e b = rndC 34 .half_up s c e b := by simp [rndCtx, big]
    rw [r] at n2
    obtain ⟨hs, hc0, hn, he⟩ := rndC_digits 34 .half_up s c e b (by omega) big
    rw [hn] at n2
    have n1 : -6143 ≤ (rndC 34 .half_up s c e b).2.2 + 34 - 1 := by
      rcases he with he | ⟨-, -, he⟩ <;> rw [he] <;> omega
    have nt : ¬ ((rndC 34 .half_up s c e b).2.2 + 34 - 1 = -6143 ∧ e + ndig c - 1 < -6143) := by omega
    have hx := exponent_limits_keep_any h (rndC 34 .half_up s c e b).1 (rndC 34 .half_up s c e b).2.1
      (rndC 34 .half_up s c e b).2.2 s c e b hc0 (by push_cast at n1 ⊢; omega) (by push_cast at n2 ⊢; omega) nt
    rw [hs] at hx
    have hx' : «exponent_limits/5» (decA (rndC 34 .half_up s c e b)) (.integer ((34 : Nat) : Int)) (.map E) (dec s c e) (boolT b) =
        .ok (.tuple #[decA (rndC 34 .half_up s c e b), atoms []]) := by
      simp only [decA, hs]; exact hx
    have fl : flagsC c b = lostSig (b || decide (c % 10 ^ (ndig c - 34) ≠ 0)) := by simp [flagsC, big]
    rw [fl]
    generalize hl : (b || decide (c % 10 ^ (ndig c - 34) ≠ 0)) = l
    have hm := merge_lost l
    obtain ⟨a, L, hS⟩ : ∃ a L, (if l then ["rounded", "inexact"] else ["rounded"]) = a :: L := by
      cases l
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    have hok := okSigs_merged l
    have hrec := recF_lost l
    rw [hS] at hm hok hrec
    have hr := handle_error_flags D h (by omega) a L hok (decA (rndC 34 .half_up s c e b)) env
    rw [hrec] at hr
    refine ⟨decA (rndC 34 .half_up s c e b), _, _, ?_, ctxVal_put_ok env _, h.put _⟩
    cases b
    · have c0' : (c : Int) ≠ 0 := by omega
      have hp := precision_fl s c e (.integer (ndig c)) (Or.inr ⟨rfl, rfl⟩) 34 .half_up false big
      rw [hl] at hp
      simp only [«context/4», ck_struct h, «context/5», boolT_false, dec_keys_coef,
        Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
      split
      · rename_i heq; simp at heq; omega
      · simp only [dec_keys3, ck_struct h, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
          coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
          ck_prec h, ck_emax h, ck_emin h, ck_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
          not_bool, rand_bool]
        have cond : (decide ((ndig c : Int) ≤ ((34 : Nat) : Int)) && !decide (6144 < e + ndig c - 1) &&
            !decide (e + ndig c - 1 < -6143)) = false := by simp; omega
        rw [cond]
        simp only [boolT_false, Mode.name] at hp hx'
        simp only [boolT_false, Mode.name, hp, ofExcept_ok_bind, hx', hm]
        exact Reach.bind hr (Reach.ok _ _)
    · have hp := precision_fl s c e (.atom "nil") (Or.inl ⟨rfl, rfl⟩) 34 .half_up true big
      rw [hl] at hp
      simp only [boolT_true, Mode.name] at hp hx'
      simp only [«context/4», ck_struct h, «context/5», boolT_true, ck_prec h, ck_round h, Mode.name,
        Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx', hm]
      exact Reach.bind hr (Reach.ok _ _)
  · have bf : b = false := by cases b; rfl; exact absurd (hb rfl) big
    subst bf
    have r : rndCtx 34 .half_up s c e false = (s, c, e) := by simp [rndCtx, big]
    rw [r] at n2
    have fl : flagsC c false = [] := by simp [flagsC, big]
    rw [fl]
    have c0' : (c : Int) ≠ 0 := by omega
    refine ⟨dec s c e, env, E, ?_, henv, h⟩
    simp only [«context/4», ck_struct h, «context/5», boolT_false, dec_keys_coef,
      Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
    split
    · rename_i heq; simp at heq; omega
    · simp only [dec_keys3, ck_struct h, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
        coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
        ck_prec h, ck_emax h, ck_emin h, ck_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
        not_bool, rand_bool]
      have cond : (decide ((ndig c : Int) ≤ ((34 : Nat) : Int)) && !decide (6144 < e + ndig c - 1) &&
          !decide (e + ndig c - 1 < -6143)) = true := by simp at n2 ⊢; omega
      rw [cond]
      exact Reach.ok _ _

end DecimalLaws
