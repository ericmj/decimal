module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.RangeLimits
public import DecimalLaws.RangeFlags

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/4` under a context with any precision `P`, rounding mode and exponent
limits, without flags, rounds a nonzero value that doesn't fit, or comes with a
sticky bit, to `P` digits by `precision/5`, applies `exponent_limits/5` to the
result and records the merged signals (`ctx4_round`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The signals `precision/5` gives for a coefficient `c` and sticky bit `b`. -/
def psC (P c : Nat) (b : Bool) : List String :=
  if P < ndig c then lostSig (b || decide (c % 10 ^ (ndig c - P) ≠ 0)) else []

/-- The digit count `precision/5` gives with its result. -/
def dgC (P c : Nat) : Nat := if P < ndig c then P else ndig c

theorem psC_ok (P c : Nat) (b : Bool) :
    psC P c b = [] ∨ psC P c b = ["rounded"] ∨ psC P c b = ["inexact", "rounded"] := by
  unfold psC lostSig
  split
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

theorem precision_small (s : Int) (c : Nat) (e : Int) (P : Nat) (m : Mode) (hc : ndig c ≤ P) :
    «precision/5» (dec s c e) (.integer (ndig c)) (.integer P) (.atom m.name) (boolT false) =
      .ok (.tuple #[dec s c e, atoms [], .integer (ndig c)]) := by
  rw [«precision/5»]
  simp only [dec_keys_coef, dec_keys4, Lynx.Except.pure_eq_ok]
  rw [precision_digits c _ (ndig c) (Or.inr ⟨rfl, rfl⟩)]
  have : ¬ (P : Int) < ndig c := by omega
  simp only [Lynx.Except.ok_bind, cmp_gt, this, decide_false, boolT_false]
  simp [boolT, Lynx.Except.guard_ok, atom_equalExact]
  rfl

/-- `context/4` on a nonzero value that doesn't fit, or comes with a sticky bit,
rounds it with `precision/5`, applies the exponent limits to the result and
records the merged signals. -/
theorem ctx4_round (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int}
    {TL : List String} (h : CtxR E P m emax emin TL (atoms [])) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (s : Int) (c : Nat) (e : Int) (b : Bool) (c0 : c ≠ 0) (hb : b = true → P < ndig c)
    (nfit : ¬ (b = false ∧ ndig c ≤ P ∧ ¬ emax < e + ndig c - 1 ∧ ¬ e + ndig c - 1 < emin))
    (V : Term) (ES : List String) (hES : okSigs ES)
    (hx : «exponent_limits/5» (decA (rndCtx P m s c e b)) (.integer (dgC P c)) (.map E) (dec s c e)
      (boolT b) = .ok (.tuple #[V, atoms ES]))
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env' E', Reach env («context/4» D (dec s c e) .nil (boolT b) (.map E)) V env' ∧
      ctxVal env' = .map E' ∧ CtxR E' P m emax emin TL (atoms (recF (mergeL (psC P c b) ES) [])) := by
  have hm := merge_eq (psC P c b) ES (psC_ok P c b)
  have hok : okSigs (mergeL (psC P c b) ES) := by
    cases ES with
    | nil =>
      rcases psC_ok P c b with h1 | h1 | h1 <;> rw [h1] <;> simp [mergeL, okSigs, okSig]
    | cons a ES =>
      have hp : okSigs (psC P c b) := by
        rcases psC_ok P c b with h1 | h1 | h1 <;> rw [h1] <;> simp [okSigs, okSig]
      exact recF_ok _ _ hES (recF_ok _ _ hp (by simp [okSigs]))
  obtain ⟨env', E', hr, he', hE'⟩ := handle_any D h hP hle _ hok V env henv
  refine ⟨env', E', ?_, he', hE'⟩
  by_cases big : P < ndig c
  · have r : rndCtx P m s c e b = rndC P m s c e b := by simp [rndCtx, big]
    have dg : dgC P c = P := by simp [dgC, big]
    have ps : psC P c b = lostSig (b || decide (c % 10 ^ (ndig c - P) ≠ 0)) := by simp [psC, big]
    rw [r, dg] at hx
    rw [ps] at hm hr
    cases b
    · have c0' : (c : Int) ≠ 0 := by omega
      have hp := precision_fl s c e (.integer (ndig c)) (Or.inr ⟨rfl, rfl⟩) P m false big
      simp only [«context/4», cr_struct h, «context/5», boolT_false, dec_keys_coef,
        Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
      split
      · rename_i heq; simp at heq; omega
      · simp only [dec_keys3, cr_struct h, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
          coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
          cr_prec h, cr_emax h, cr_emin h, cr_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
          not_bool, rand_bool]
        have cond : (decide ((ndig c : Int) ≤ (P : Int)) && !decide (emax < e + ndig c - 1) &&
            !decide (e + ndig c - 1 < emin)) = false := by simp; omega
        rw [cond]
        simp only [boolT_false] at hp hx
        simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
        exact Reach.bind hr (Reach.ok _ _)
    · have hp := precision_fl s c e (.atom "nil") (Or.inl ⟨rfl, rfl⟩) P m true big
      simp only [boolT_true] at hp hx
      simp only [«context/4», cr_struct h, «context/5», boolT_true, cr_prec h, cr_round h,
        Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx, hm]
      exact Reach.bind hr (Reach.ok _ _)
  · have bf : b = false := by cases b; rfl; exact absurd (hb rfl) big
    subst bf
    have r : rndCtx P m s c e false = (s, c, e) := by simp [rndCtx, big]
    have dg : dgC P c = ndig c := by simp [dgC, big]
    have ps : psC P c false = [] := by simp [psC, big]
    rw [r, dg] at hx
    rw [ps] at hm hr
    have hp := precision_small s c e P m (by omega)
    have c0' : (c : Int) ≠ 0 := by omega
    simp only [«context/4», cr_struct h, «context/5», boolT_false, dec_keys_coef,
      Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
    split
    · rename_i heq; simp at heq; omega
    · simp only [dec_keys3, cr_struct h, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
        coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
        cr_prec h, cr_emax h, cr_emin h, cr_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
        not_bool, rand_bool]
      have cond : (decide ((ndig c : Int) ≤ (P : Int)) && !decide (emax < e + ndig c - 1) &&
          !decide (e + ndig c - 1 < emin)) = false := by
        have nf : ¬ (¬ emax < e + ndig c - 1 ∧ ¬ e + ndig c - 1 < emin) := fun hh => nfit ⟨rfl, by omega, hh⟩
        simp; omega
      rw [cond]
      simp only [decA, boolT_false] at hx hp
      simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
      exact Reach.bind hr (Reach.ok _ _)

end DecimalLaws
