module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Pure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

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

theorem ctx4_writes (d : Dispatcher) (s : Int) (c : Nat) (e : Int) (b : Bool) :
    ∃ v : Term,
      (b = false → c ≠ 0 → c < 10 ^ 34 → -6176 ≤ e → e ≤ 6111 → v = dec s c e) ∧
      ∀ G : List String, Writes («context/4» d (dec s c e) .nil (boolT b) (ctxF (atoms G))) v := by
  cases b
  · by_cases c0 : c = 0
    · subst c0
      obtain ⟨R, ES, hES, hx, -⟩ := exponent_limits_ok s 0 e 1 .nil s 0 e false
      obtain ⟨S, hS, hm⟩ := merge_signals_ok [] ES (Or.inl rfl) hES
      refine ⟨R, (fun _ h => absurd rfl h), fun G => ?_⟩
      simp only [boolT_false, Int.natCast_zero, Int.natCast_one] at hx hm
      simp only [«context/4», ctx_keys_struct, «context/5», boolT_false, Int.natCast_zero, dec_keys_coef,
        Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const,
        exponent_limits_flags, hx, ofExcept_ok_bind, atoms_nil] 
      simp only [atoms_nil] at hm
      simp only [hm, ofExcept_ok_bind]
      exact handle_error_finish d S G hS R _ rfl
    · have c0' : (c : Int) ≠ 0 := by omega
      have rband (a b : Bool) :
          (Result.ok (boolT a) : Result Term).andAlso (Result.ok (boolT b)) = Result.ok (boolT (a && b)) := by
        cases a <;> cases b <;> rfl
      have reduce : ∀ (G : List String) (v : Term) (fits : Bool),
          (fits = (decide ((ndig c : Int) ≤ 34) && !decide (6144 < e + ndig c - 1) &&
            !decide (e + ndig c - 1 < -6143))) →
          Writes (match boolT fits with
              | Term.atom "false" => do
                let lynxGenerated12 ← Result.ofExcept
                  («precision/5» (dec s (↑c) e) (.integer (ndig c)) (.integer 34) (.atom "half_up") (Term.atom "false"))
                match lynxGenerated12 with
                  | Term.tuple { toList := [«_v_result@1», «_v_prec_signals@1», _71] } => do
                    let lynxGenerated13 ← Result.ofExcept
                      («exponent_limits/5» «_v_result@1» _71 (ctxF (atoms G)) (dec s (↑c) e) (Term.atom "false"))
                    match lynxGenerated13 with
                      | Term.tuple { toList := [«_v_result@2», «_v_exp_signals@1»] } => do
                        let _v_6 ← Result.ofExcept («merge_signals/3» Term.nil «_v_prec_signals@1» «_v_exp_signals@1»)
                        let lynxGenerated6 ← «handle_error/4» d _v_6 (Term.atom "nil") «_v_result@2» (ctxF (atoms G))
                        match lynxGenerated6 with
                          | Term.tuple { toList := [Term.atom "ok", _v_5] } => Result.ok _v_5
                          | Term.tuple { toList := [Term.atom "error", _v_6] } => do
                            let _10 ← Result.ofExcept (Error.«exception/1» d _v_6)
                            Result.error (Exception.error _10)
                          | _11 => Result.error (Exception.error (Term.tuple #[Term.atom "case_clause", _11]))
                      | _5 => Result.error (Exception.error (Term.tuple #[Term.atom "badmatch", _5]))
                  | _5 => Result.error (Exception.error (Term.tuple #[Term.atom "badmatch", _5]))
              | Term.atom "true" => Result.ok (dec s (↑c) e)
              | _11 => Result.error (Exception.error (Term.tuple #[Term.atom "case_clause", _11]))) v →
          Writes («context/4» d (dec s c e) .nil (boolT false) (ctxF (atoms G))) v := by
        intro G v fits hf h
        simp only [«context/4», ctx_keys_struct, «context/5», boolT_false, dec_keys_coef,
          Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
        split
        · rename_i heq; simp at heq; omega
        · simp only [dec_keys3, ctx_keys_struct, Result.guard_eq, Result.tryWith_ok, Term.isMember,
            atom_equalExact, String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false,
            ite_true, coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers»,
            Erlang.erlang.«-/2_integers», ctx_keys_precision, ctx_keys_emax, ctx_keys_emin, Result.pure_eq_ok,
            cmp_le, above_emax_int, below_emin_int, not_bool, ctx_keys_rounding, rband, ← hf]
          exact h
      by_cases fits : (ndig c : Int) ≤ 34 ∧ ¬ (6144 < e + ndig c - 1) ∧ ¬ (e + ndig c - 1 < -6143)
      · refine ⟨dec s c e, fun _ _ _ _ _ => rfl, fun G => reduce G _ true (by simp [fits]) ?_⟩
        exact writes_ok _
      · obtain ⟨q, e', PS, dg, hq, hPS, hp, exP⟩ :=
          precision_ok s c e (.integer (ndig c)) (ndig c) (Or.inr ⟨rfl, rfl⟩) false
        obtain ⟨qn, rfl⟩ := Int.eq_ofNat_of_zero_le hq
        obtain ⟨R, ES, hES, hx, exE⟩ := exponent_limits_ok s qn e' dg .nil s c e false
        obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES hPS hES
        refine ⟨R, ?_, fun G => reduce G _ false (by
          by_cases h1 : (ndig c : Int) ≤ 34 <;> by_cases h2 : (6144 : Int) < e + ndig c - 1 <;>
            by_cases h3 : e + ndig c - 1 < (-6143 : Int) <;> simp [h1, h2, h3] <;> omega) ?_⟩
        · intro _ _ hc he1 he2
          have nd : ndig c ≤ 34 := (lt_pow_iff c 34 (by omega)).mp hc
          obtain ⟨h1, h2, h3, h4⟩ := exP nd rfl
          subst h3 h4
          have hqn : qn = c := by omega
          subst hqn h2
          exact exE c0 rfl rfl rfl rfl he1 (by omega) rfl
        · simp only [boolT_false] at hp hx
          simp only [hp, ofExcept_ok_bind, exponent_limits_flags, hx, hm]
          exact handle_error_finish d S G hS R _ rfl
  · obtain ⟨q, e', PS, dg, hq, hPS, hp, -⟩ := precision_ok s c e (.atom "nil") (ndig c) (Or.inl ⟨rfl, rfl⟩) true
    obtain ⟨qn, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain ⟨R, ES, hES, hx, -⟩ := exponent_limits_ok s qn e' dg .nil s c e true
    obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES hPS hES
    refine ⟨R, (fun h => by cases h), fun G => ?_⟩
    simp only [boolT_true] at hp hx
    simp only [«context/4», ctx_keys_struct, «context/5», boolT_true, ctx_keys_precision, ctx_keys_rounding,
      Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, exponent_limits_flags, hx, hm]
    exact handle_error_finish d S G hS R _ rfl

end DecimalLaws
