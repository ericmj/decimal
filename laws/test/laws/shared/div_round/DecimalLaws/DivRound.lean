module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx5

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/5` on a 35-digit coefficient, as a division passes it: the default
context rounds it to 34 digits with `:half_up`, which looks only at the
dropped digit, and the exponent stays within the limits.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The 34 leading digits of a 35-digit coefficient rounded with `:half_up`. -/
def rinc (C : Nat) : Nat := C / 10 + if 5 ≤ C % 10 then 1 else 0

/-- The coefficient of the rounded value: a carry to `10 ^ 34` drops a zero. -/
def rq (C : Nat) : Nat := if rinc C = 10 ^ 34 then rinc C / 10 else rinc C

/-- The exponent that a carry adds. -/
def rc (C : Nat) : Int := if rinc C = 10 ^ 34 then 1 else 0

def rsig (C : Nat) (b : Bool) : List String :=
  if C % 10 ≠ 0 ∨ b = true then ["inexact", "rounded"] else ["rounded"]

theorem split_digits_one (C : Nat) (b : Term) :
    «split_digits/3» (.integer C) (.integer 1) b =
      .ok (.tuple #[.integer (C / 10 : Nat), .integer (C % 10 : Nat), b]) := by
  rw [«split_digits/3».eq_def]
  simp [div_nat, rem_nat]

theorem do_precision_35 (s : Int) (C : Nat) (E0 : Int) (b : Bool) :
    «do_precision/7» (.integer s) (.integer C) (.integer 35) (.integer E0) (.integer 34)
        (.atom "half_up") (boolT b) =
      .ok (.tuple #[dec s (rq C) (E0 + 1 + rc C), atoms (rsig C b), .integer 34]) := by
  rw [«do_precision/7»]
  simp only [min_int, Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind,
    show min (35 : Int) 34 = 34 by decide, show (35 : Int) - 34 = 1 by decide, split_digits_one,
    increment_half_up, pow10_nat, isMember_bool, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool]
  have p34 : «pow10/1» (.integer 34) = .ok (.integer (10 ^ 34)) := pow10_nat 34
  have hq : Lynx.Except.guard (Except.ok (boolT !decide (5 ≤ ((C % 10 : Nat) : Int))))
      (fun _ => Except.ok (Term.integer ((C / 10 : Nat) : Int)))
      (fun _ => Erlang.erlang.«+/2» (Term.integer ((C / 10 : Nat) : Int)) (Term.integer 1)) =
      Except.ok (Term.integer (rinc C : Nat)) := by
    unfold rinc
    by_cases h : 5 ≤ C % 10
    · rw [decide_eq_true (by omega : 5 ≤ ((C % 10 : Nat) : Int))]
      simp only [Bool.not_true, boolT_false, guard_false, Erlang.erlang.«+/2_integers», h, ite_true]
      simp
    · rw [decide_eq_false (by omega : ¬ 5 ≤ ((C % 10 : Nat) : Int))]
      simp only [Bool.not_false, boolT_true, guard_true, h, ite_false]
      simp
  have hs : Lynx.Except.guard (Except.ok (boolT !(!decide (((C % 10 : Nat) : Int) = 0) || b)))
      (fun _ => Except.ok (Term.list [Term.atom "rounded"]))
      (fun _ => Except.ok (Term.list [Term.atom "inexact", Term.atom "rounded"])) =
      Except.ok (atoms (rsig C b)) := by
    unfold rsig
    by_cases h : C % 10 = 0
    · rw [decide_eq_true (by omega : ((C % 10 : Nat) : Int) = 0)]
      cases b <;> simp [h, guard_true, guard_false, atoms]
    · rw [decide_eq_false (by omega : ¬ ((C % 10 : Nat) : Int) = 0)]
      simp [h, guard_true, guard_false, atoms]
  simp only [hq, hs, p34, Lynx.Except.ok_bind, cmp_eq]
  unfold rq rc
  by_cases top : rinc C = 10 ^ 34
  · rw [decide_eq_true (by rw [top]; simp : ((rinc C : Nat) : Int) = 10 ^ 34)]
    simp [top, div_nat, dec]
  · rw [decide_eq_false (by intro h; apply top; omega : ¬ ((rinc C : Nat) : Int) = 10 ^ 34)]
    simp [top, dec]

theorem precision_35 (s : Int) (C : Nat) (E0 : Int) (digits : Term) (hd : DigitsArg C digits 35) (b : Bool) :
    «precision/5» (dec s C E0) digits (.integer 34) (.atom "half_up") (boolT b) =
      .ok (.tuple #[dec s (rq C) (E0 + 1 + rc C), atoms (rsig C b), .integer 34]) := by
  rw [«precision/5»]
  simp only [dec_keys_coef, dec_keys4, Lynx.Except.pure_eq_ok]
  rw [precision_digits C digits 35 hd]
  simp only [Lynx.Except.ok_bind, cmp_gt, show decide ((34 : Int) < ((35 : Nat) : Int)) = true by decide,
    boolT_true]
  exact do_precision_35 s C E0 b

theorem exponent_limits_mid (s : Int) (q : Nat) (e : Int) (dg : Int) (F u b : Term) (q0 : q ≠ 0)
    (lo : -6143 < e + dg - 1) (hi : e + dg - 1 ≤ 6144) :
    «exponent_limits/5» (dec s q e) (.integer dg) (ctxF F) u b = .ok (.tuple #[dec s q e, atoms []]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have q0' : (q : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ctx_keys_struct,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ctx_keys_emax,
    ctx_keys_emin, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
    coef_length_nat, cmp_lt]
  have n1 : ¬ (6144 : Int) < e + dg - 1 := by omega
  have n2 : ¬ e + dg - 1 < (-6143 : Int) := by omega
  have n3 : ¬ e + dg - 1 = (-6143 : Int) := by omega
  split
  · rename_i heq; simp at heq; omega
  · simp [n1, n2, n3, boolT, atoms]

/-- The signals a division passes to `context/5`. -/
def DivSigs (L : List String) : Prop := L = [] ∨ L = ["inexact", "rounded"]

theorem merge_div (L : List String) (hL : DivSigs L) (C : Nat) (b : Bool) :
    ∃ S, okSigs S ∧ «merge_signals/3» (atoms L) (atoms (rsig C b)) Term.nil = .ok (atoms S) := by
  unfold rsig
  rcases hL with rfl | rfl <;> split
  · exact ⟨["rounded", "inexact"], by simp [okSigs, okSig], rfl⟩
  · exact ⟨["rounded"], by simp [okSigs, okSig], rfl⟩
  · exact ⟨["inexact", "rounded"], by simp [okSigs, okSig], rfl⟩
  · exact ⟨["inexact", "rounded"], by simp [okSigs, okSig], rfl⟩

theorem rinc_ge (C : Nat) : C / 10 ≤ rinc C := by
  unfold rinc; split <;> omega

theorem rinc_le (C : Nat) : rinc C ≤ C / 10 + 1 := by
  unfold rinc; split <;> omega

theorem rq_pos (C : Nat) (h : 10 ^ 34 ≤ C) : 0 < rq C := by
  have := rinc_ge C
  unfold rq; split
  · rename_i e; rw [e]; decide
  · omega

theorem ctx5_round (d : Dispatcher) (s : Int) (C : Nat) (E0 : Int) (L : List String) (hL : DivSigs L)
    (b : Bool) (digits : Term) (hd : DigitsArg C digits 35) (h1 : -6176 ≤ E0) (h2 : E0 ≤ 6109)
    (G : List String) :
    Writes («context/5» d (dec s C E0) (atoms L) (boolT b) (ctxF (atoms G)) digits)
      (dec s (rq C) (E0 + 1 + rc C)) := by
  have nd : ndig C = 35 := by rcases hd with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have c0 : C ≠ 0 := by intro h; subst h; simp [ndig] at nd
  have hC : 10 ^ 34 ≤ C := by have := ndig_le C (by omega); rw [nd] at this; exact this
  have hq := rq_pos C hC
  have rc01 : rc C = 0 ∨ rc C = 1 := by unfold rc; split <;> simp
  have hx := exponent_limits_mid s (rq C) (E0 + 1 + rc C) 34 (atoms G) (dec s C E0) (boolT b) (by omega)
    (by omega) (by omega)
  obtain ⟨S, hS, hm⟩ := merge_div L hL C b
  have hp := precision_35 s C E0 digits hd b
  simp only [atoms_nil] at hx
  cases b
  · simp only [boolT_false] at hp hx
    simp only [«context/5», ctx_keys_struct, dec_keys_coef, Term.atom.injEq, String.reduceEq,
      imp_self, reduceCtorEq, false_and, and_false, forall_const, boolT_false]
    split
    · rename_i heq; simp at heq; omega
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals
      simp only [dec_keys3, ctx_keys_struct, rguard_true, rguard_false, isMember_int_bool, isMember_nil_bool,
        String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true,
        coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
        ctx_keys_precision, ctx_keys_emax, ctx_keys_emin, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
        not_bool, ctx_keys_rounding, rand_bool, nd]
      simp only [Int.cast_ofNat_Int, Int.reduceLE, decide_false, Bool.false_and, boolT_false]
      have hp' := precision_35 s C E0 (.integer 35) (Or.inr ⟨rfl, nd.symm⟩) false
      simp only [boolT_false, Int.cast_ofNat_Int] at hp'
      simp only [hp', ofExcept_ok_bind, hx, hm]
      exact handle_error_finish d S G hS _ _ rfl
  · simp only [boolT_true] at hp hx
    simp only [«context/5», ctx_keys_struct, boolT_true, ctx_keys_precision, ctx_keys_rounding,
      Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx, hm]
    exact handle_error_finish d S G hS _ _ rfl

end DecimalLaws
