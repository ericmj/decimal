module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.RangeLimits
public import DecimalLaws.RangeFlags

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/4` under the default context without flags rounds an operand that
stands for an exact decimal to `fitV` of it and leaves the flags `fitF` lists
(`ctx4_fit`). A zero has its exponent held between etiny and emax, a value that
fits is returned as is, and any other value is rounded to 34 digits by
`precision/5` (`ctx4_round`) and then overflows, goes through `subnormal/3`,
or is kept, as `exponent_limits/5` decides from the rounded adjusted exponent,
which is the exact one or one more.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The signals `precision/5` gives for a coefficient `c` and sticky bit `b`. -/
def psC (c : Nat) (b : Bool) : List String :=
  if 34 < ndig c then lostSig (b || decide (c % 10 ^ (ndig c - 34) ≠ 0)) else []

/-- The digit count `precision/5` gives with its result. -/
def dgC (c : Nat) : Nat := if 34 < ndig c then 34 else ndig c

theorem psC_ok (c : Nat) (b : Bool) : psC c b = [] ∨ psC c b = ["rounded"] ∨ psC c b = ["inexact", "rounded"] := by
  unfold psC lostSig
  split
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

theorem precision_small (s : Int) (c : Nat) (e : Int) (hc : ndig c ≤ 34) :
    «precision/5» (dec s c e) (.integer (ndig c)) (.integer 34) (.atom "half_up") (boolT false) =
      .ok (.tuple #[dec s c e, atoms [], .integer (ndig c)]) := by
  obtain ⟨q, e', PS, dg, -, -, hp, hf⟩ := precision_ok s c e (.integer (ndig c)) (ndig c) (Or.inr ⟨rfl, rfl⟩) false
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hf hc rfl
  exact hp

/-- `context/4` on a nonzero value that doesn't fit, or comes with a sticky bit,
rounds it with `precision/5`, applies the exponent limits to the result and
records the merged signals. -/
theorem ctx4_round (D : Dispatcher) {E : List (Term × Term)} (h : CtxOk E 34 .half_up (atoms []))
    (s : Int) (c : Nat) (e : Int) (b : Bool) (c0 : c ≠ 0) (hb : b = true → 34 < ndig c)
    (nfit : ¬ (b = false ∧ ndig c ≤ 34 ∧ ¬ 6144 < e + ndig c - 1 ∧ ¬ e + ndig c - 1 < -6143))
    (V : Term) (ES : List String) (hES : okSigs ES)
    (hx : «exponent_limits/5» (decA (rndCtx 34 .half_up s c e b)) (.integer (dgC c)) (.map E) (dec s c e)
      (boolT b) = .ok (.tuple #[V, atoms ES]))
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env' E', Reach env («context/4» D (dec s c e) .nil (boolT b) (.map E)) V env' ∧
      ctxVal env' = .map E' ∧ CtxOk E' 34 .half_up (atoms (recF (mergeL (psC c b) ES) [])) := by
  have hm := merge_eq (psC c b) ES (psC_ok c b)
  have hok : okSigs (mergeL (psC c b) ES) := by
    cases ES with
    | nil =>
      rcases psC_ok c b with h1 | h1 | h1 <;> rw [h1] <;> simp [mergeL, okSigs, okSig]
    | cons a ES =>
      have hp : okSigs (psC c b) := by rcases psC_ok c b with h1 | h1 | h1 <;> rw [h1] <;> simp [okSigs, okSig]
      exact recF_ok _ _ hES (recF_ok _ _ hp (by simp [okSigs]))
  obtain ⟨env', E', hr, he', hE'⟩ := handle_any D h _ hok V env henv
  refine ⟨env', E', ?_, he', hE'⟩
  by_cases big : 34 < ndig c
  · have r : rndCtx 34 .half_up s c e b = rndC 34 .half_up s c e b := by simp [rndCtx, big]
    have dg : dgC c = 34 := by simp [dgC, big]
    have ps : psC c b = lostSig (b || decide (c % 10 ^ (ndig c - 34) ≠ 0)) := by simp [psC, big]
    rw [r, dg] at hx
    rw [ps] at hm hr
    cases b
    · have c0' : (c : Int) ≠ 0 := by omega
      have hp := precision_fl s c e (.integer (ndig c)) (Or.inr ⟨rfl, rfl⟩) 34 .half_up false big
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
        simp only [boolT_false, Mode.name] at hp hx
        simp only [boolT_false, Mode.name, hp, ofExcept_ok_bind, hx, hm]
        exact Reach.bind hr (Reach.ok _ _)
    · have hp := precision_fl s c e (.atom "nil") (Or.inl ⟨rfl, rfl⟩) 34 .half_up true big
      simp only [boolT_true, Mode.name] at hp hx
      simp only [«context/4», ck_struct h, «context/5», boolT_true, ck_prec h, ck_round h, Mode.name,
        Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx, hm]
      exact Reach.bind hr (Reach.ok _ _)
  · have bf : b = false := by cases b; rfl; exact absurd (hb rfl) big
    subst bf
    have r : rndCtx 34 .half_up s c e false = (s, c, e) := by simp [rndCtx, big]
    have dg : dgC c = ndig c := by simp [dgC, big]
    have ps : psC c false = [] := by simp [psC, big]
    rw [r, dg] at hx
    rw [ps] at hm hr
    have nf : ¬ (¬ 6144 < e + ndig c - 1 ∧ ¬ e + ndig c - 1 < -6143) := fun hh => nfit ⟨rfl, by omega, hh⟩
    have hp := precision_small s c e (by omega)
    have c0' : (c : Int) ≠ 0 := by omega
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
      simp only [decA, boolT_false] at hx hp
      rw [show ((34 : Nat) : Int) = 34 from rfl]
      simp only [boolT_false, Mode.name, hp, ofExcept_ok_bind, hx, hm]
      exact Reach.bind hr (Reach.ok _ _)

end DecimalLaws
