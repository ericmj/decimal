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

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`Decimal.sqrt/1` on a positive finite decimal in a context of precision 34
passes `sqrt_context/3` the integer square root of the scaled coefficient
(`sqrtPre`): divided back by the scale with exponent `floor(e / 2)` when it is
exact, and otherwise with the scaled exponent and a sticky bit.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The coefficient, exponent and sticky bit that the iteration on `n`, the
operand scaled by `10 ^ (2 * s)`, passes to `sqrt_context/3`. -/
def sqrtPre6 (n s : Nat) (e : Int) : Nat × Int × Bool :=
  if Nat.sqrt n * Nat.sqrt n = n then (Nat.sqrt n / 10 ^ s, e / 2, false)
  else (Nat.sqrt n, e / 2 - s, true)

theorem isMember_true_f : (Term.atom "true").isMember [Term.atom "false", Term.atom "nil"] = .atom "false" :=
  isMember_bool true

theorem isMember_false_t : (Term.atom "false").isMember [Term.atom "false", Term.atom "nil"] = .atom "true" :=
  isMember_bool false

theorem rpure_t (v : Term) : (pure v : Result Term) = .ok v := rfl

theorem do_sqrt6_code (D : Dispatcher) (n s : Nat) (e : Int) (ctx : Term) (seed : Nat) (hn : 1 ≤ n)
    (hseed : Nat.sqrt n ≤ seed) :
    «do_sqrt/6» D (.integer n) (.integer s) (.integer e) (.atom "true") ctx (.integer seed) =
      «sqrt_context/3» D (dec 1 (sqrtPre6 n s e).1 (sqrtPre6 n s e).2.1) (boolT (sqrtPre6 n s e).2.2) ctx := by
  simp only [«do_sqrt/6», bsr_one_int, sqrt_loop_spec n hn seed hseed, Result.ofExcept_ok, rok_bind]
  have pt : (pure (Term.atom "true") : Result Term) = .ok (.atom "true") := rfl
  simp only [pt, rand_true, Erlang.erlang.«*/2_integers», Erlang.erlang.«=:=/2_integers», Result.ofExcept_ok,
    rok_bind]
  unfold sqrtPre6
  by_cases ex : n.sqrt * n.sqrt = n
  · have ex' : ((n.sqrt : Int) * (n.sqrt : Int) = (n : Int)) := by exact_mod_cast ex
    simp only [ex', ex, ite_true, Term.true, isMember_true_f, rguard_false, Erlang.erlang.«>=/2_integers»,
      show (0 : Int) ≤ (s : Int) by omega, Result.ofExcept_ok, rok_bind, pow10_nat, rpure_t, boolT_false]
    rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega : (0 : Int) ≤ (n.sqrt : Int))
      (Int.pow_ne_zero (by decide))]
    push_cast
    rfl
  · have ex' : ¬((n.sqrt : Int) * (n.sqrt : Int) = (n : Int)) := by exact_mod_cast ex
    simp only [ex', ex, ite_false, Term.false, isMember_false_t, rguard_true, Erlang.erlang.«-/2_integers»,
      Result.ofExcept_ok, rok_bind, rpure_t, boolT_true]

theorem bsl_one_nat (s : Nat) :
    Erlang.erlang.«bsl/2» (.integer s) (.integer 1) = .ok (.integer ((2 * s : Nat) : Int)) := by
  show Except.ok (Term.integer ((s : Int) <<< (1 : Nat))) = _
  congr 2

theorem sqrt_sq (m : Nat) : Nat.sqrt (m * m) = m := by
  have a := sqrt_le_of_sq (Nat.le_refl (m * m))
  have b := sqrt_lt_of_lt_sq (n := m * m) (g := m + 1) (by
    have := Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ m)
    rw [Nat.succ_mul, Nat.mul_succ] at this ⊢
    omega)
  omega

theorem floor_nonneg (q : Rat) (h : 0 ≤ q) : 0 ≤ q.floor := Rat.le_floor_iff.mpr (by exact_mod_cast h)

set_option exponentiation.threshold 300 in
/-- `sqrt_seed/2` on an operand below `10 ^ 70` returns a seed at or above its
integer square root. -/
theorem sqrt_seed_code (N : Nat) (h1 : 1 ≤ N) (h2 : N < 10 ^ 70) :
    ∃ t : Nat, «sqrt_seed/2» (.integer N) (.integer 34) = .ok (.integer t) ∧ Nat.sqrt N ≤ t := by
  obtain ⟨p, est, q, hp, he, hq, qn, qb⟩ := seedB_spec N h1
    (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by decide)))
  obtain ⟨t, ht, tb⟩ := trunc_seed q qn _ qb
  have h300 : (N : Int) < 10 ^ 300 := by
    have : (10 : Nat) ^ 70 < 10 ^ 300 := Nat.pow_lt_pow_right (by decide) (by decide)
    have h' : N < 10 ^ 300 := by omega
    exact_mod_cast h'
  refine ⟨t + 1, ?_, by omega⟩
  have hl : (N : Int) < 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := Int.lt_of_lt_of_le h300 (by decide)
  rw [«sqrt_seed/2», Erlang.erlang.«</2_integers», ite_eq_left_of_eq_true _ _ (by simp [hl])]
  simp only [Term.true, guard_true, hp, he, hq, ht, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»]
  rfl

/-- `do_sqrt/4` on a coefficient `c` and a shift `s` from 17 to 34 passes
`sqrt_context/3` what the iteration on the scaled operand does. -/
theorem do_sqrt4_code (D : Dispatcher) (c s : Nat) (e : Int) (ctx : Term) (hc : 1 ≤ c) (hs1 : 17 ≤ s)
    (hs2 : s ≤ 34) (hN : c * 10 ^ (2 * s) < 10 ^ 70)
    (hctx : Term.getMapKeys [.atom "precision"] ctx = [.integer 34]) :
    «do_sqrt/4» D (.integer c) (.integer s) (.integer e) ctx =
      «sqrt_context/3» D (dec 1 (sqrtPre6 (c * 10 ^ (2 * s)) s e).1 (sqrtPre6 (c * 10 ^ (2 * s)) s e).2.1)
        (boolT (sqrtPre6 (c * 10 ^ (2 * s)) s e).2.2) ctx := by
  have hN1 : 1 ≤ c * 10 ^ (2 * s) := Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  by_cases hA : c ≤ 2 ^ 53
  · obtain ⟨p, est, hp, he, en, hs⟩ := seedA_spec c hc hA
    obtain ⟨P, q1, q2, hP, hq1, hq2, q2n, q2b⟩ := hs s (by omega)
    obtain ⟨t, ht, tb⟩ := trunc_seed q2 q2n _ q2b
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
      unfold sqrtPre6
      rw [hR, ite_eq_left_of_eq_true _ _ (by simp [sq]), dv]
      rfl
    · have hr' : ¬((rn : Int) * rn = c) := by exact_mod_cast hr
      simp only [hr', ite_false, Term.false, show (s : Int) ≤ 140 by omega, ite_true, Term.true, hP, hq1, hq2, ht,
        Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», bsl_one_nat, pow10_nat,
        Erlang.erlang.«*/2_integers»]
      rw [show (t : Int) + 1 = ((t + 1 : Nat) : Int) by omega,
        show (c : Int) * 10 ^ (2 * s) = ((c * 10 ^ (2 * s) : Nat) : Int) by push_cast; rfl]
      exact do_sqrt6_code D _ s e ctx (t + 1) hN1 (by omega)
  · have big : ¬ (c : Int) ≤ 9007199254740992 := by omega
    rw [«do_sqrt/4»]
    simp only [Erlang.erlang.«=</2_integers», Erlang.erlang.«>=/2_integers», Result.ofExcept_ok, big,
      show (0 : Int) ≤ (s : Int) by omega, ite_true, ite_false, Term.true, Term.false, rand_false, rguard_false,
      rok_bind, bsl_one_nat, pow10_nat, Erlang.erlang.«*/2_integers»]
    rw [show (c : Int) * 10 ^ (2 * s) = ((c * 10 ^ (2 * s) : Nat) : Int) by push_cast; rfl, «do_sqrt/5»]
    simp only [hctx, rpure_t, rok_bind]
    obtain ⟨t, ht, tb⟩ := sqrt_seed_code _ hN1 hN
    rw [ht, Result.ofExcept_ok, rok_bind]
    exact do_sqrt6_code D _ s e ctx t hN1 tb

theorem band_one_int (e : Int) : Erlang.erlang.«band/2» (.integer e) (.integer 1) = .ok (.integer (e % 2)) := by
  cases e with
  | ofNat n =>
    have := band_one n
    simp only [Int.ofNat_eq_natCast] at this ⊢
    rw [this]; congr 2
  | negSucc n =>
    show Except.ok (Term.integer (Int.ofNat (1 ^^^ (1 &&& n)))) = _
    rw [Nat.and_comm, Nat.and_one_is_mod]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp <;> omega

/-- The shift `sqrt/1` scales the coefficient by: the root of the scaled
coefficient has 35 digits. -/
def sqrtShift (c : Nat) (e : Int) : Nat := if e % 2 = 0 then 35 - (ndig c + 1) / 2 else 35 - (ndig c / 2 + 1)

/-- The coefficient made even in exponent. -/
def sqrtCoef (c : Nat) (e : Int) : Nat := if e % 2 = 0 then c else c * 10

/-- The scaled operand whose integer square root `sqrt/1` takes. -/
def sqrtN (c : Nat) (e : Int) : Nat := sqrtCoef c e * 10 ^ (2 * sqrtShift c e)

/-- What `sqrt/1` passes to `sqrt_context/3` for `c * 10 ^ e`. -/
def sqrtPre (c : Nat) (e : Int) : Nat × Int × Bool := sqrtPre6 (sqrtN c e) (sqrtShift c e) e

theorem sqrt_shift_range (c : Nat) (e : Int) (c0 : 1 ≤ c) (hc : c < 10 ^ 34) :
    17 ≤ sqrtShift c e ∧ sqrtShift c e ≤ 34 ∧ 1 ≤ sqrtN c e ∧ sqrtN c e < 10 ^ 70 := by
  have n34 : ndig c ≤ 34 := ndig_le_of_lt c 34 (by omega) hc
  have nl := ndig_lt c
  have n1 := ndig_pos c
  have key : ∃ a, sqrtCoef c e < 10 ^ a ∧ 1 ≤ sqrtCoef c e ∧ a + 2 * sqrtShift c e ≤ 70 := by
    unfold sqrtCoef sqrtShift
    split
    · exact ⟨ndig c, nl, c0, by omega⟩
    · refine ⟨ndig c + 1, by rw [Nat.pow_succ]; omega, by omega, by omega⟩
  obtain ⟨a, ha, h1, hs⟩ := key
  refine ⟨by unfold sqrtShift; split <;> omega, by unfold sqrtShift; split <;> omega, ?_, ?_⟩
  · exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · unfold sqrtN
    calc sqrtCoef c e * 10 ^ (2 * sqrtShift c e) < 10 ^ a * 10 ^ (2 * sqrtShift c e) :=
          Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by omega))
      _ = 10 ^ (a + 2 * sqrtShift c e) := by rw [Nat.pow_add]
      _ ≤ 10 ^ 70 := Nat.pow_le_pow_right (by omega) hs

theorem sq_keys_coef_sign (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer s] := id rfl

theorem sqrt_code (D D' : Dispatcher) (hD : D.inner = some D') (c : Nat) (e : Int) (c0 : 1 ≤ c)
    (hc : c < 10 ^ 34) :
    ∃ body : Term → Result Term, «sqrt/1» D (dec 1 c e) = Elixir.Decimal.Context.«get/0» D' >>= body ∧
      ∀ ctx, Term.getMapKeys [.atom "precision"] ctx = [.integer 34] →
        body ctx = «sqrt_context/3» D' (dec 1 (sqrtPre c e).1 (sqrtPre c e).2.1) (boolT (sqrtPre c e).2.2) ctx := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  have c0' : ¬ (c : Int) = 0 := by omega
  simp only [«sqrt/1», dec_keys_coef, dec_keys3, dec_keys_sign, sq_keys_coef_sign, dec_keys4,
    Term.atom.injEq, Term.integer.injEq, String.reduceEq, c0', reduceCtorEq, imp_self, false_and, and_false]
  split
  · rename_i heq; simp at heq; omega
  refine ⟨_, rfl, fun ctx hctx => ?_⟩
  simp only [hctx, rpure_t, rok_bind, Erlang.erlang.«+/2_integers», Result.ofExcept_ok, coef_length_nat,
    band_one_int]
  obtain ⟨s1, s2, n1, n2⟩ := sqrt_shift_range c e c0 hc
  have n34 : ndig c ≤ 34 := ndig_le_of_lt c 34 (by omega) hc
  unfold sqrtPre sqrtN at *
  by_cases he : e % 2 = 0
  · have hs : sqrtShift c e = 35 - (ndig c + 1) / 2 := by simp [sqrtShift, he]
    have hco : sqrtCoef c e = c := by simp [sqrtCoef, he]
    rw [hco] at n2 n1 ⊢
    rw [he]
    simp only [bsr_one_int, Result.ofExcept_ok, rok_bind, Erlang.erlang.«-/2_integers»]
    rw [show (34 + 1 : Int) - ((ndig c : Int) + 1) / 2 = ((sqrtShift c e : Nat) : Int) by rw [hs]; omega]
    exact do_sqrt4_code D' c _ e ctx c0 s1 s2 n2 hctx
  · have he1 : e % 2 = 1 := by omega
    have hs : sqrtShift c e = 35 - (ndig c / 2 + 1) := by simp [sqrtShift, he]
    have hco : sqrtCoef c e = c * 10 := by simp [sqrtCoef, he]
    rw [hco] at n2 n1 ⊢
    rw [he1]
    simp only [bsr_one_int, Result.ofExcept_ok, rok_bind, Erlang.erlang.«-/2_integers», Erlang.erlang.«+/2_integers»,
      Erlang.erlang.«*/2_integers»]
    rw [show (34 + 1 : Int) - ((ndig c : Int) / 2 + 1) = ((sqrtShift c e : Nat) : Int) by rw [hs]; omega,
      show (c : Int) * 10 = ((c * 10 : Nat) : Int) by push_cast; rfl]
    exact do_sqrt4_code D' (c * 10) _ e ctx (by omega) s1 s2 n2 hctx

end DecimalLaws
