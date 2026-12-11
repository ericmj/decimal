module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.Digits
public import DecimalLaws.Pure
public import DecimalLaws.Ctx
public import DecimalLaws.SqrtLoop
public import DecimalLaws.SqrtFloat
public import DecimalLaws.SqrtSpecial
public import DecimalLaws.SqrtCode

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`Decimal.sqrt/1` on a positive finite decimal in a context of any precision
`P` passes `sqrt_context/3` the integer square root of the coefficient scaled
by `10 ^ (2 * s)` for a shift `s` that gives the root `P + 1` digits, the
operand truncated when `s` is negative (`sqrt_code_any`). An exact root goes
back to the exponent `floor(e / 2)` without a sticky bit, and any other root
keeps the scaled exponent with one (`sqrtPreA`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The operand scaled by `10 ^ (2 * s)`, truncated when `s` is negative. -/
def opN (c : Nat) (s : Int) : Nat := if 0 ≤ s then c * 10 ^ (2 * s.toNat) else c / 10 ^ (2 * (-s).toNat)

/-- Whether the scaled operand lost no digits. -/
def opX (c : Nat) (s : Int) : Bool := decide (0 ≤ s) || decide (c % 10 ^ (2 * (-s).toNat) = 0)

/-- A root of the scaled operand scaled back by `10 ^ s`. -/
def unshift (r : Nat) (s : Int) : Nat := if 0 ≤ s then r / 10 ^ s.toNat else r * 10 ^ (-s).toNat

/-- The coefficient, exponent and sticky bit that the iteration on `n`, the
operand scaled by `10 ^ (2 * s)` and exact when `x`, passes to
`sqrt_context/3`. -/
def sqrtPreA (n : Nat) (s e : Int) (x : Bool) : Nat × Int × Bool :=
  if x = true ∧ Nat.sqrt n * Nat.sqrt n = n then (unshift (Nat.sqrt n) s, e / 2, false)
  else (Nat.sqrt n, e / 2 - s, true)

theorem rpure_bool (b : Bool) : (pure (boolT b) : Result Term) = .ok (boolT b) := rfl

theorem isMember_boolT (b : Bool) :
    (boolT b).isMember [Term.atom "false", Term.atom "nil"] = boolT !b := by
  cases b
  · exact isMember_false_t
  · exact isMember_true_f

theorem do_sqrt6_any (D : Dispatcher) (n : Nat) (s e : Int) (x : Bool) (ctx : Term) (seed : Nat) (hn : 1 ≤ n)
    (hseed : Nat.sqrt n ≤ seed) :
    «do_sqrt/6» D (.integer n) (.integer s) (.integer e) (boolT x) ctx (.integer seed) =
      «sqrt_context/3» D (dec 1 (sqrtPreA n s e x).1 (sqrtPreA n s e x).2.1) (boolT (sqrtPreA n s e x).2.2) ctx := by
  simp only [«do_sqrt/6», bsr_one_int, sqrt_loop_spec n hn seed hseed, Result.ofExcept_ok, rok_bind]
  unfold sqrtPreA
  cases x
  · simp only [boolT_false, rpure_t, rand_false, Bool.false_eq_true, false_and, ite_false, isMember_false_t,
      rguard_true, Erlang.erlang.«-/2_integers», Result.ofExcept_ok, rok_bind, rpure_t, boolT_true]
  · simp only [boolT_true, rpure_t, rand_true, Erlang.erlang.«*/2_integers», Erlang.erlang.«=:=/2_integers»,
      Result.ofExcept_ok, rok_bind, true_and]
    by_cases ex : n.sqrt * n.sqrt = n
    · have ex' : ((n.sqrt : Int) * (n.sqrt : Int) = (n : Int)) := by exact_mod_cast ex
      simp only [ex', ex, ite_true, Term.true, isMember_true_f, rguard_false, Erlang.erlang.«>=/2_integers»,
        Result.ofExcept_ok, rok_bind, rpure_t, boolT_false]
      unfold unshift
      by_cases hs : 0 ≤ s
      · simp only [hs, decide_true, ite_true, Term.true, pow10_int s hs, Result.ofExcept_ok, rok_bind]
        rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega : (0 : Int) ≤ (n.sqrt : Int))
          (Int.pow_ne_zero (by decide))]
        push_cast
        rfl
      · simp only [hs, decide_false, ite_false, Term.false, Erlang.erlang.«-/1_integer»,
          pow10_int (-s) (by omega), Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»]
        push_cast
        rfl
    · have ex' : ¬((n.sqrt : Int) * (n.sqrt : Int) = (n : Int)) := by exact_mod_cast ex
      simp only [ex', ex, ite_false, Term.false, isMember_false_t, rguard_true, Erlang.erlang.«-/2_integers»,
        Result.ofExcept_ok, rok_bind, rpure_t, boolT_true]

set_option exponentiation.threshold 300 in
/-- `sqrt_seed/2` on an operand whose root has at most `P + 1` digits returns a
seed at or above its integer square root. -/
theorem sqrt_seed_any (N P : Nat) (h1 : 1 ≤ N) (h2 : N < 10 ^ (2 * P + 2)) :
    ∃ t : Nat, «sqrt_seed/2» (.integer N) (.integer P) = .ok (.integer t) ∧ Nat.sqrt N ≤ t := by
  have lit : (10 : Nat) ^ 300 = 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide
  by_cases small : N < 10 ^ 300
  · obtain ⟨p, est, q, hp, he, hq, qn, qb⟩ := seedB_spec N h1 small
    obtain ⟨t, ht, tb⟩ := trunc_seed q qn _ qb
    refine ⟨t + 1, ?_, by omega⟩
    have hl : (N : Int) < 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by omega
    rw [«sqrt_seed/2», Erlang.erlang.«</2_integers», ite_eq_left_of_eq_true _ _ (by simp [hl])]
    simp only [Term.true, guard_true, hp, he, hq, ht, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»]
    rfl
  · refine ⟨10 ^ (P + 1), ?_, ?_⟩
    · have hl : ¬ (N : Int) < 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by omega
      rw [«sqrt_seed/2», Erlang.erlang.«</2_integers», ite_eq_right_of_eq_false _ _ (by simp [hl])]
      simp only [Term.false, guard_false, Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind]
      rw [show (P : Int) + 1 = ((P + 1 : Nat) : Int) by omega, pow10_nat]
      rfl
    · apply Nat.le_of_lt (sqrt_lt_of_lt_sq _)
      rw [← Nat.pow_add, show P + 1 + (P + 1) = 2 * P + 2 by omega]
      exact h2

theorem do_sqrt5_any (D : Dispatcher) (n : Nat) (s e : Int) (x : Bool) (ctx : Term) (P : Nat) (hn : 1 ≤ n)
    (hn2 : n < 10 ^ (2 * P + 2)) (hctx : Term.getMapKeys [.atom "precision"] ctx = [.integer P]) :
    «do_sqrt/5» D (.integer n) (.integer s) (.integer e) (boolT x) ctx =
      «sqrt_context/3» D (dec 1 (sqrtPreA n s e x).1 (sqrtPreA n s e x).2.1) (boolT (sqrtPreA n s e x).2.2) ctx := by
  obtain ⟨t, ht, tb⟩ := sqrt_seed_any n P hn hn2
  rw [«do_sqrt/5»]
  simp only [hctx, rpure_t, rok_bind, ht, Result.ofExcept_ok]
  exact do_sqrt6_any D n s e x ctx t hn tb

theorem opN_nat (c s : Nat) : opN c s = c * 10 ^ (2 * s) := by simp [opN]

theorem opX_nat (c s : Nat) : opX c s = true := by simp [opX]

/-- `do_sqrt/4` on a coefficient `c` and a shift `s` passes `sqrt_context/3`
what the iteration on the scaled operand does. -/
theorem do_sqrt4_any (D : Dispatcher) (c : Nat) (s e : Int) (ctx : Term) (P : Nat) (hc : 1 ≤ c)
    (hn1 : 1 ≤ opN c s) (hn2 : opN c s < 10 ^ (2 * P + 2))
    (hctx : Term.getMapKeys [.atom "precision"] ctx = [.integer P]) :
    «do_sqrt/4» D (.integer c) (.integer s) (.integer e) ctx =
      «sqrt_context/3» D (dec 1 (sqrtPreA (opN c s) s e (opX c s)).1 (sqrtPreA (opN c s) s e (opX c s)).2.1)
        (boolT (sqrtPreA (opN c s) s e (opX c s)).2.2) ctx := by
  by_cases hs0 : 0 ≤ s
  · obtain ⟨s, rfl⟩ : ∃ sn : Nat, s = sn := ⟨s.toNat, by omega⟩
    rw [opN_nat] at hn1 hn2 ⊢
    rw [opX_nat]
    have hN : ((c : Int) * 10 ^ (2 * s) = ((c * 10 ^ (2 * s) : Nat) : Int)) := by push_cast; rfl
    by_cases hA : c ≤ 2 ^ 53
    · obtain ⟨p, est, hp, he, en, hsd⟩ := seedA_spec c hc hA
      rw [«do_sqrt/4»]
      simp only [Erlang.erlang.«=</2_integers», Erlang.erlang.«>=/2_integers», Result.ofExcept_ok,
        show (c : Int) ≤ 9007199254740992 by omega, show (0 : Int) ≤ (s : Int) by omega, ite_true, Term.true,
        rand_true, rguard_true, hp, he, rok_bind, trunc_floor est en]
      obtain ⟨rn, hrn⟩ : ∃ rn : Nat, est.toRat.floor = rn :=
        ⟨est.toRat.floor.toNat, by have := floor_nonneg _ en; omega⟩
      rw [hrn]
      simp only [Erlang.erlang.«*/2_integers», Erlang.erlang.«==/2_integers», Result.ofExcept_ok, rok_bind]
      by_cases hr : rn * rn = c
      · have hr' : ((rn : Int) * rn = c) := by exact_mod_cast hr
        simp only [hr', ite_true, Term.true, bsr_one_int, Result.ofExcept_ok, rok_bind, rpure_t]
        have sq : rn * 10 ^ s * (rn * 10 ^ s) = c * 10 ^ (2 * s) := by
          rw [← hr, show 2 * s = s + s by omega, Nat.pow_add, Nat.mul_mul_mul_comm]
        have hR : Nat.sqrt (c * 10 ^ (2 * s)) = rn * 10 ^ s := by rw [← sq, sqrt_sq]
        have dv : rn * 10 ^ s / 10 ^ s = rn := Nat.mul_div_cancel _ (Nat.pow_pos (by omega))
        unfold sqrtPreA unshift
        rw [hR, ite_eq_left_of_eq_true _ _ (by simp [sq])]
        simp only [show (0 : Int) ≤ (s : Int) by omega, ite_true, Int.toNat_natCast, dv]
        rfl
      · have hr' : ¬((rn : Int) * rn = c) := by exact_mod_cast hr
        by_cases h140 : s ≤ 140
        · obtain ⟨P', q1, q2, hP, hq1, hq2, q2n, q2b⟩ := hsd s h140
          obtain ⟨t, ht, tb⟩ := trunc_seed q2 q2n _ q2b
          simp only [hr', ite_false, Term.false, show (s : Int) ≤ 140 by omega, ite_true, Term.true, hP, hq1,
            hq2, ht, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», bsl_one_nat, pow10_nat,
            Erlang.erlang.«*/2_integers»]
          rw [show (t : Int) + 1 = ((t + 1 : Nat) : Int) by omega, hN]
          exact do_sqrt6_any D _ s e true ctx (t + 1) hn1 (by omega)
        · simp only [hr', ite_false, Term.false, show ¬ (s : Int) ≤ 140 by omega, Result.ofExcept_ok, rok_bind,
            bsl_one_nat, pow10_nat, Erlang.erlang.«*/2_integers»]
          rw [hN]
          exact do_sqrt5_any D _ s e true ctx P hn1 hn2 hctx
    · have big : ¬ (c : Int) ≤ 9007199254740992 := by omega
      rw [«do_sqrt/4»]
      simp only [Erlang.erlang.«=</2_integers», Erlang.erlang.«>=/2_integers», Result.ofExcept_ok, big,
        show (0 : Int) ≤ (s : Int) by omega, ite_true, ite_false, Term.true, Term.false, rand_false, rguard_false,
        rok_bind, bsl_one_nat, pow10_nat, Erlang.erlang.«*/2_integers»]
      rw [hN]
      exact do_sqrt5_any D _ s e true ctx P hn1 hn2 hctx
  · obtain ⟨k, hk⟩ : ∃ k : Nat, -s = k := ⟨(-s).toNat, by omega⟩
    have hsk : (-s).toNat = k := by omega
    have hn : opN c s = c / 10 ^ (2 * k) := by simp [opN, hs0, hsk]
    have hx : opX c s = decide (c % 10 ^ (2 * k) = 0) := by simp [opX, hs0, hsk]
    rw [hn] at hn1 hn2 ⊢
    rw [hx]
    have p0 : 10 ^ (2 * k) ≠ 0 := by simp
    have hb : (if ((c % 10 ^ (2 * k) : Nat) : Int) = 0 then Term.true else Term.false) =
        boolT (decide (c % 10 ^ (2 * k) = 0)) := by
      by_cases h : c % 10 ^ (2 * k) = 0
      · have h' : ((c % 10 ^ (2 * k) : Nat) : Int) = 0 := by omega
        rw [ite_t h']; simp [h, boolT]
      · have h' : ¬ ((c % 10 ^ (2 * k) : Nat) : Int) = 0 := by omega
        rw [ite_f h']; simp [h, boolT]
    rw [«do_sqrt/4»]
    simp only [Erlang.erlang.«=</2_integers», Erlang.erlang.«>=/2_integers», Result.ofExcept_ok,
      show ¬ (0 : Int) ≤ s by omega, ite_false, Term.false]
    have e10 : ((10 : Int) ^ (2 * k)) = ((10 ^ (2 * k) : Nat) : Int) := by push_cast; rfl
    by_cases hA : (c : Int) ≤ 9007199254740992
    all_goals
      simp only [hA, ite_true, ite_false, Term.true, Term.false, rand_true, rand_false, rguard_false,
        Erlang.erlang.«>=/2_integers», Result.ofExcept_ok, show ¬ (0 : Int) ≤ s by omega, rok_bind,
        Erlang.erlang.«-/1_integer», hk, bsl_one_nat, pow10_nat, e10]
      simp only [div_nat _ _ p0, rem_nat _ _ p0, Result.ofExcept_ok, rok_bind, Erlang.erlang.«=:=/2_integers»]
      rw [hb]
      exact do_sqrt5_any D _ s e _ ctx P hn1 hn2 hctx

/-- The shift `sqrt/1` scales the coefficient by in a context of precision `P`:
the root of the scaled coefficient has `P + 1` digits. -/
def sqrtShiftA (P c : Nat) (e : Int) : Int :=
  if e % 2 = 0 then (P : Int) + 1 - ((ndig c : Int) + 1) / 2 else (P : Int) + 1 - ((ndig c : Int) / 2 + 1)

/-- What `sqrt/1` passes to `sqrt_context/3` for `c * 10 ^ e` in a context of
precision `P`. -/
def sqrtPreP (P c : Nat) (e : Int) : Nat × Int × Bool :=
  sqrtPreA (opN (sqrtCoef c e) (sqrtShiftA P c e)) (sqrtShiftA P c e) e (opX (sqrtCoef c e) (sqrtShiftA P c e))

theorem sqrt_code_any (D D' : Dispatcher) (hD : D.inner = some D') (c : Nat) (e : Int) (c0 : 1 ≤ c) :
    ∃ body : Term → Result Term, «sqrt/1» D (dec 1 c e) = Elixir.Decimal.Context.«get/0» D' >>= body ∧
      ∀ ctx (P : Nat), Term.getMapKeys [.atom "precision"] ctx = [.integer P] →
        1 ≤ opN (sqrtCoef c e) (sqrtShiftA P c e) → opN (sqrtCoef c e) (sqrtShiftA P c e) < 10 ^ (2 * P + 2) →
        body ctx = «sqrt_context/3» D' (dec 1 (sqrtPreP P c e).1 (sqrtPreP P c e).2.1)
          (boolT (sqrtPreP P c e).2.2) ctx := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  have c0' : ¬ (c : Int) = 0 := by omega
  simp only [«sqrt/1», dec_keys_coef, dec_keys3, dec_keys_sign, sq_keys_coef_sign, dec_keys4,
    Term.atom.injEq, Term.integer.injEq, String.reduceEq, c0', reduceCtorEq, imp_self, false_and, and_false]
  split
  · rename_i heq; simp at heq; omega
  refine ⟨_, rfl, fun ctx P hctx n1 n2 => ?_⟩
  simp only [hctx, rpure_t, rok_bind, Erlang.erlang.«+/2_integers», Result.ofExcept_ok, coef_length_nat,
    band_one_int]
  unfold sqrtPreP at *
  by_cases he : e % 2 = 0
  · have hs : sqrtShiftA P c e = (P : Int) + 1 - ((ndig c : Int) + 1) / 2 := by simp [sqrtShiftA, he]
    have hco : sqrtCoef c e = c := by simp [sqrtCoef, he]
    rw [hco] at n2 n1 ⊢
    rw [he]
    simp only [bsr_one_int, Result.ofExcept_ok, rok_bind, Erlang.erlang.«-/2_integers»]
    rw [← hs]
    exact do_sqrt4_any D' c _ e ctx P c0 n1 n2 hctx
  · have he1 : e % 2 = 1 := by omega
    have hs : sqrtShiftA P c e = (P : Int) + 1 - ((ndig c : Int) / 2 + 1) := by simp [sqrtShiftA, he]
    have hco : sqrtCoef c e = c * 10 := by simp [sqrtCoef, he]
    rw [hco] at n2 n1 ⊢
    rw [he1]
    simp only [bsr_one_int, Result.ofExcept_ok, rok_bind, Erlang.erlang.«-/2_integers»,
      Erlang.erlang.«+/2_integers», Erlang.erlang.«*/2_integers»]
    rw [← hs]
    rw [show (c : Int) * 10 = ((c * 10 : Nat) : Int) by push_cast; rfl]
    exact do_sqrt4_any D' (c * 10) _ e ctx P (by omega) n1 n2 hctx

end DecimalLaws
