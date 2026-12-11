module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.AnyCtx4

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/5` with the signals and digit count a division passes it, under a
context with any precision `P` and rounding mode: a coefficient of more than
`P` digits is rounded as `precision/5` does (`ctx5_round_any`), and without
signals or a digit count it is `context/4` (`ctx5_nil_any`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem merge_inexact (L PS ES : List String) (hL0 : L = ["inexact", "rounded"])
    (hPS : PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) (hES : okSigs ES) :
    ∃ S, okSigs S ∧ «merge_signals/3» (atoms L) (atoms PS) (atoms ES) = .ok (atoms S) := by
  have hL : okSigs L := by subst hL0; simp [okSigs, okSig]
  have hp : okSigs PS := by rcases hPS with rfl | rfl <;> simp [okSigs, okSig]
  cases ES with
  | nil => subst hL0; rcases hPS with rfl | rfl <;> exact ⟨["inexact", "rounded"], hL, rfl⟩
  | cons a ES =>
    refine ⟨recF (a :: ES) (recF PS L), recF_ok _ _ hES (recF_ok _ _ hp hL), ?_⟩
    rw [atoms_cons, «merge_signals/3»]
    · simp only [reduceCtorEq, imp_self, forall_const, Lynx.Except.ok_bind]
      rw [put_uniq_atoms, Lynx.Except.ok_bind, ← atoms_cons, put_uniq_atoms]
    all_goals (intro _ h; cases h)

theorem ctx5_round_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {G : List String}
    (h : CtxOk E P m (atoms G)) (hP : 1 ≤ P) (s : Int) (c : Nat) (e : Int) (b : Bool) (digits : Term)
    (hd : DigitsArg c digits (ndig c)) (hc : P < ndig c)
    (n1 : -6143 ≤ (rndC P m s c e b).2.2 + P - 1) (n2 : (rndC P m s c e b).2.2 + P - 1 ≤ 6144)
    (env : Environment) :
    ∃ env', Reach env («context/5» D (dec s c e) (atoms ["inexact", "rounded"]) (boolT b) (.map E) digits)
      (decA (rndC P m s c e b)) env' := by
  obtain ⟨ES, hES, hx⟩ := exponent_limits_rnd_any h hP s c e b hc n1 n2
  obtain ⟨PS, hPS, hp⟩ := precision_any s c e (if b then digits else .integer (ndig c))
    (by cases b; exact Or.inr ⟨rfl, rfl⟩; exact hd) P m b hc
  obtain ⟨S, hS, hm⟩ := merge_inexact _ PS ES rfl hPS hES
  obtain ⟨env', hr⟩ := handle_error_reach D h hP S hS (decA (rndC P m s c e b)) env
  refine ⟨env', ?_⟩
  have c0 : (c : Int) ≠ 0 := by
    intro h0; have : c = 0 := by omega
    subst this; rw [ndig_zero] at hc; omega
  cases b
  · simp only [boolT_false, Bool.false_eq_true, ite_false] at hp hx
    simp only [«context/5», ck_struct h, dec_keys_coef, Term.atom.injEq, String.reduceEq,
      imp_self, reduceCtorEq, false_and, and_false, forall_const, boolT_false]
    split
    · rename_i heq; simp at heq; omega
    have cond : (decide ((ndig c : Int) ≤ P) && !decide (6144 < e + ndig c - 1) &&
        !decide (e + ndig c - 1 < -6143)) = false := by simp; omega
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals
      simp only [dec_keys3, ck_struct h, rguard_true, rguard_false, isMember_int_bool, isMember_nil_bool,
        String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers»,
        Erlang.erlang.«-/2_integers», ck_prec h, ck_emax h, ck_emin h, ck_round h, Result.pure_eq_ok, cmp_le,
        above_emax_int, below_emin_int, not_bool, rand_bool]
      rw [cond]
      simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
      exact Reach.bind hr (Reach.ok _ _)
  · simp only [boolT_true, ite_true] at hp hx
    simp only [«context/5», ck_struct h, boolT_true, ck_prec h, ck_round h,
      Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx, hm]
    exact Reach.bind hr (Reach.ok _ _)

theorem ctx5_nil_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term}
    (h : CtxOk E P m F) (num b : Term) :
    «context/5» D num .nil b (.map E) (.atom "nil") = «context/4» D num .nil b (.map E) := by
  simp only [«context/4», ck_struct h]

theorem exponent_limits_zero_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F)
    (s e : Int) (dg u b : Term) (h1 : -6143 - (P : Int) + 1 ≤ e) (h2 : e ≤ 6144) :
    «exponent_limits/5» (dec s 0 e) dg (.map E) u b = .ok (.tuple #[dec s 0 e, .nil]) := by
  have n1 : ¬ (6144 : Int) < e := by omega
  have n2 : ¬ e < -6143 - (P : Int) + 1 := by omega
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  simp [ck_emax_emin h, ne_int_atom, Term.true, cmp_gt, cmp_lt, etiny_any h, is_map_dec, update_exp_dec, n1, n2,
    boolT]

/-- `context/4` returns a zero whose exponent is from etiny to emax as is. -/
theorem ctx4_zero_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term}
    (h : CtxOk E P m F) (s e : Int) (h1 : -6143 - (P : Int) + 1 ≤ e) (h2 : e ≤ 6144) (env : Environment) :
    ∃ env', Reach env («context/4» D (dec s 0 e) .nil (boolT false) (.map E)) (dec s 0 e) env' := by
  refine ⟨env, ?_⟩
  simp only [«context/4», ck_struct h, «context/5», boolT_false, dec_keys_coef, Term.atom.injEq, String.reduceEq,
    imp_self, reduceCtorEq, false_and, and_false, forall_const,
    exponent_limits_zero_any h s e _ _ _ h1 h2, ofExcept_ok_bind]
  have hm : «merge_signals/3» Term.nil Term.nil Term.nil = .ok Term.nil := by simp [«merge_signals/3»]
  simp only [hm, ofExcept_ok_bind, «handle_error/4»]
  exact Reach.ok _ _

end DecimalLaws
