module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Code

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/5` with the signals and digit count `round/3` passes it: a value that
fits the precision and whose exponent is within the context is returned as is,
with only the given signals and, below emin, Subnormal recorded.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem ofExcept_ok_bind (v : α) (f : α → Result β) : (Result.ofExcept (.ok v) >>= f) = f v := id rfl

/-- `handle_error` followed by the match every caller makes on its reply. -/
theorem handle_error_finish (d : Dispatcher) (L G : List String) (hL : okSigs L) (R : Term)
    (f : Term → Result Term)
    (hf : f (.tuple #[.atom "ok", R]) = .ok R) :
    Writes («handle_error/4» d (atoms L) (.atom "nil") R (ctxF (atoms G)) >>= f) R := by
  apply writes_bind (handle_error_writes d L G hL R)
  rw [hf]; exact writes_ok R

theorem exponent_limits_zero (s e : Int) (dg F u b : Term) (h1 : -6176 ≤ e) (h2 : e ≤ 6144) :
    «exponent_limits/5» (dec s 0 e) dg (ctxF F) u b = .ok (.tuple #[dec s 0 e, .nil]) := by
  have n1 : ¬ (6144 : Int) < e := by omega
  have n2 : ¬ e < (-6176 : Int) := by omega
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  simp [ctx_keys_emax_emin, ne_int_atom, Term.true, cmp_gt, cmp_lt, etiny_ctx, is_map_dec, update_exp_dec, n1, n2,
    boolT]

theorem merge_signals_gen (L ES : List String) (hL : okSigs L) (hES : okSigs ES) :
    ∃ S, okSigs S ∧ «merge_signals/3» (atoms L) Term.nil (atoms ES) = .ok (atoms S) := by
  cases ES with
  | nil => exact ⟨L, hL, by simp [«merge_signals/3»]⟩
  | cons a ES =>
    refine ⟨recF (a :: ES) (recF [] L), recF_ok _ _ hES (recF_ok _ _ (by simp [okSigs]) hL), ?_⟩
    rw [atoms_cons, «merge_signals/3»]
    · simp only [reduceCtorEq, imp_self, forall_const, Lynx.Except.ok_bind]
      rw [show (Term.nil : Term) = atoms [] from rfl, put_uniq_atoms, Lynx.Except.ok_bind,
        ← atoms_cons, put_uniq_atoms]
    all_goals (intro _ h; cases h)

theorem isMember_int_bool (n : Int) :
    (Term.integer n).isMember [Term.atom "false", Term.atom "nil"] = .atom "false" := by
  simp only [Term.isMember, Term.equalExact_eq_decide, Term.fuel]
  simp [Term.compareExact, Term.Compare.compareStep]

theorem isMember_nil_bool : (Term.atom "nil").isMember [Term.atom "false", Term.atom "nil"] = .atom "true" := by
  simp [Term.isMember, atom_equalExact]

theorem rguard_tt {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "true")) body next = body () := by
  simp

theorem rguard_ff {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "false")) body next = next () := by
  simp

theorem rand_bool (a b : Bool) :
    (Result.ok (boolT a) : Result Term).andAlso (Result.ok (boolT b)) = Result.ok (boolT (a && b)) := by
  cases a <;> cases b <;> rfl

theorem ctx5_writes (d : Dispatcher) (s : Int) (c : Nat) (e : Int) (L : List String) (hL : okSigs L)
    (digits : Term) (hd : DigitsArg c digits (ndig c)) (hn : ndig c ≤ 34) (h1 : -6176 ≤ e)
    (h2 : e + ndig c - 1 ≤ 6144) (G : List String) :
    Writes («context/5» d (dec s c e) (atoms L) (.atom "false") (ctxF (atoms G)) digits) (dec s c e) := by
  have np := ndig_pos c
  by_cases c0 : c = 0
  · subst c0
    simp only [«context/5», ctx_keys_struct, Int.natCast_zero, dec_keys_coef, Term.atom.injEq, String.reduceEq,
      imp_self, reduceCtorEq, false_and, and_false, forall_const,
      exponent_limits_zero s e _ _ _ _ (by omega) (by omega), ofExcept_ok_bind]
    have hm : «merge_signals/3» (atoms L) Term.nil Term.nil = .ok (atoms L) := by simp [«merge_signals/3»]
    simp only [hm, ofExcept_ok_bind]
    exact handle_error_finish d L G hL _ _ rfl
  · have c0' : (c : Int) ≠ 0 := by omega
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals
      simp only [«context/5», ctx_keys_struct, dec_keys_coef, Term.atom.injEq, String.reduceEq,
        imp_self, reduceCtorEq, false_and, and_false, forall_const]
      split
      · rename_i heq; simp at heq; omega
    all_goals
      simp only [dec_keys3, ctx_keys_struct, rguard_tt, rguard_ff, isMember_int_bool, isMember_nil_bool, String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true,
        coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
        ctx_keys_precision, ctx_keys_emax, ctx_keys_emin, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
        not_bool, ctx_keys_rounding, rand_bool]
    all_goals
      by_cases below : e + ndig c - 1 < -6143
      · have hb : (decide ((ndig c : Int) ≤ 34) && !decide (6144 < e + ndig c - 1) &&
            !decide (e + ndig c - 1 < -6143)) = false := by simp [below]
        rw [hb]
        obtain ⟨q, e', PS, dg, -, -, hp, exP⟩ :=
          precision_ok s c e (.integer (ndig c)) (ndig c) (Or.inr ⟨rfl, rfl⟩) false
        obtain ⟨hq, he', hPS, hdg⟩ := exP hn rfl
        rw [hq, he', hPS, hdg] at hp
        obtain ⟨R, ES, hES, hx, exE⟩ := exponent_limits_ok s c e (ndig c) (atoms G) s c e false
        have hR := exE c0 rfl rfl rfl rfl h1 h2 rfl
        subst hR
        obtain ⟨S, hS, hm⟩ := merge_signals_gen L ES hL hES
        simp only [boolT_false, atoms_nil] at hp hx hm
        simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
        exact handle_error_finish d S G hS (dec s c e) _ rfl
      · have hb : (decide ((ndig c : Int) ≤ 34) && !decide (6144 < e + ndig c - 1) &&
            !decide (e + ndig c - 1 < -6143)) = true := by simp [below]; omega
        rw [hb]
        cases L with
        | nil => exact writes_ok _
        | cons a L =>
          simp only [boolT_true, atoms_cons]
          exact handle_error_finish d (a :: L) G hL (dec s c e) _ rfl

end DecimalLaws
