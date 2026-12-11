module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Strip
public import DecimalLaws.AnyCtx5
public import DecimalLaws.PrecDivModel

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`Decimal.div/2` of two finite decimals with nonzero coefficients under a
context with any precision `P` and rounding mode: `div_adjust/2` scales the
coefficients to the same number of digits, the dividend's at least the
divisor's, `div_calc/4` divides the scaled dividend by the divisor into
`P + 1` digits, or fewer when the quotient is exact, and `context/5` rounds
that to `divCode` (`div_reach`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The coefficients `div_adjust/2` aligns and the power of ten it shifts them by. -/
def divAdjP (A B : Nat) : Nat × Nat × Int :=
  if ndig A ≤ ndig B then
    if A * 10 ^ (ndig B - ndig A) < B then
      (A * 10 ^ (ndig B - ndig A) * 10, B, ((ndig B - ndig A : Nat) : Int) + 1)
    else (A * 10 ^ (ndig B - ndig A), B, ((ndig B - ndig A : Nat) : Int))
  else
    if A < B * 10 ^ (ndig A - ndig B) then
      (A * 10, B * 10 ^ (ndig A - ndig B), -((ndig A - ndig B : Nat) : Int) + 1)
    else (A, B * 10 ^ (ndig A - ndig B), -((ndig A - ndig B : Nat) : Int))

theorem div_adjust4_specP (A B : Nat) :
    «div_adjust/4» (.integer A) (.integer (ndig A)) (.integer B) (.integer (ndig B)) =
      .ok (.tuple #[.integer (divAdjP A B).1, .integer (divAdjP A B).2.1, .integer (divAdjP A B).2.2]) := by
  unfold «div_adjust/4»
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», cmp_ge]
  unfold divAdjP
  by_cases le : ndig A ≤ ndig B
  · have p := pow10_nat (ndig B - ndig A)
    rw [show ((ndig B : Int) - ndig A) = ((ndig B - ndig A : Nat) : Int) by omega] at *
    simp only [show decide ((0 : Int) ≤ ((ndig B - ndig A : Nat) : Int)) = true by simp, boolT_true, le,
      ite_true, p, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Lynx.Except.pure_eq_ok, cmp_lt]
    by_cases lt : A * 10 ^ (ndig B - ndig A) < B
    · rw [decide_eq_true (by exact_mod_cast lt)]
      simp [lt, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»]
    · rw [decide_eq_false (by exact_mod_cast lt)]
      simp [lt]
  · have p := pow10_nat (ndig A - ndig B)
    have n : ¬ (0 : Int) ≤ (ndig B : Int) - ndig A := by omega
    have g : -((ndig B : Int) - ndig A) = ((ndig A - ndig B : Nat) : Int) := by omega
    simp only [decide_eq_false n, boolT_false, le, ite_false, Erlang.erlang.«-/1_integer», g, p,
      Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Lynx.Except.pure_eq_ok, cmp_lt]
    by_cases lt : A < B * 10 ^ (ndig A - ndig B)
    · rw [decide_eq_true (by exact_mod_cast lt)]
      simp [lt, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»]
      omega
    · rw [decide_eq_false (by exact_mod_cast lt)]
      simp [lt]
      omega

theorem div_adjust2_specP (A B : Nat) :
    «div_adjust/2» (.integer A) (.integer B) =
      .ok (.tuple #[.integer (divAdjP A B).1, .integer (divAdjP A B).2.1, .integer (divAdjP A B).2.2]) := by
  unfold «div_adjust/2»
  simp only [coef_length_nat, Lynx.Except.ok_bind, div_adjust4_specP]

/-- Two numbers with the same digit count are within a factor of ten of each other. -/
theorem same_digitsP (x y : Nat) (hy : 0 < y) (h : ndig x = ndig y) : x < 10 * y := by
  have lx := ndig_lt x
  have ly := ndig_le y hy
  have := ndig_pos y
  rw [h] at lx
  have e : 10 ^ ndig y = 10 * 10 ^ (ndig y - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  omega

theorem divAdjP_props (A B : Nat) (hA : 0 < A) (hB : 0 < B) :
    ∃ k1 k2 : Nat, (divAdjP A B).1 = A * 10 ^ k1 ∧ (divAdjP A B).2.1 = B * 10 ^ k2 ∧
      (divAdjP A B).2.2 = (k1 : Int) - k2 ∧ (divAdjP A B).2.1 ≤ (divAdjP A B).1 ∧
      (divAdjP A B).1 < 10 * (divAdjP A B).2.1 := by
  have pA := ndig_pos A
  have pB := ndig_pos B
  unfold divAdjP
  by_cases le : ndig A ≤ ndig B
  · have m := ndig_mul A (ndig B - ndig A) hA
    have pw : 0 < 10 ^ (ndig B - ndig A) := Nat.pos_of_ne_zero (by simp)
    have ap : 0 < A * 10 ^ (ndig B - ndig A) := Nat.mul_pos hA pw
    simp only [le, ite_true]
    by_cases lt : A * 10 ^ (ndig B - ndig A) < B
    · simp only [lt, ite_true]
      refine ⟨ndig B - ndig A + 1, 0, by rw [Nat.pow_succ, Nat.mul_assoc], by simp, by omega, ?_, ?_⟩
      · have := same_digitsP B (A * 10 ^ (ndig B - ndig A)) ap (by omega)
        omega
      · omega
    · simp only [lt, ite_false]
      refine ⟨ndig B - ndig A, 0, rfl, by simp, by omega, by omega, ?_⟩
      exact same_digitsP _ B hB (by omega)
  · have m := ndig_mul B (ndig A - ndig B) hB
    have pw : 0 < 10 ^ (ndig A - ndig B) := Nat.pos_of_ne_zero (by simp)
    have bp : 0 < B * 10 ^ (ndig A - ndig B) := Nat.mul_pos hB pw
    simp only [le, ite_false]
    by_cases lt : A < B * 10 ^ (ndig A - ndig B)
    · simp only [lt, ite_true]
      refine ⟨1, ndig A - ndig B, by simp, rfl, by omega, ?_, by omega⟩
      have := same_digitsP (B * 10 ^ (ndig A - ndig B)) A hA (by omega)
      omega
    · simp only [lt, ite_false]
      refine ⟨0, ndig A - ndig B, by simp, rfl, by omega, by omega, ?_⟩
      exact same_digitsP A _ bp (by omega)

/-- The number of trailing zeros an exact quotient drops. -/
def stripKP (C : Nat) (adj : Int) (P : Nat) : Int := min (strip C 0).2 (adj + P)

/-- What `div_calc/4` returns for aligned coefficients and precision `P`. -/
def divCalcP (a b P : Nat) (adj : Int) : Term :=
  if a * 10 ^ P % b ≠ 0 then
    .tuple #[.integer (a * 10 ^ P / b : Nat), .integer (adj + P), .integer (a * 10 ^ P % b : Nat),
      atoms ["inexact", "rounded"], .integer (P + 1 : Nat)]
  else if adj + P < 0 then
    .tuple #[.integer (a * 10 ^ P / b : Nat), .integer (adj + P), .integer 0, .nil, .integer (P + 1 : Nat)]
  else
    .tuple #[.integer (((strip (a * 10 ^ P / b) 0).1 : Int) *
        10 ^ ((strip (a * 10 ^ P / b) 0).2 - stripKP (a * 10 ^ P / b) adj P).toNat),
      .integer (adj + P - stripKP (a * 10 ^ P / b) adj P), .integer 0, .nil, .atom "nil"]

theorem div_calc_specP (a b P : Nat) (adj : Int) (hb : 0 < b) :
    «div_calc/4» (.integer a) (.integer b) (.integer adj) (.integer P) = .ok (divCalcP a b P adj) := by
  unfold «div_calc/4» divCalcP
  have sc : (a : Int) * 10 ^ P = ((a * 10 ^ P : Nat) : Int) := by simp
  simp only [pow10_nat, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», sc, div_nat _ _ (by omega : b ≠ 0),
    rem_nat _ _ (by omega : b ≠ 0), cmp_ne, Erlang.erlang.«+/2_integers»]
  by_cases r0 : a * 10 ^ P % b = 0
  · rw [decide_eq_true (by exact_mod_cast r0 : ((a * 10 ^ P % b : Nat) : Int) = 0)]
    simp only [Bool.not_true, boolT_false, r0, ne_eq, not_true_eq_false, ite_false, cmp_lt,
      Lynx.Except.ok_bind]
    by_cases neg : adj + P < 0
    · rw [decide_eq_true neg]
      simp [neg, atoms]
    · rw [decide_eq_false neg]
      simp only [boolT_false, neg, ite_false, strip_code, Lynx.Except.ok_bind, min_int,
        Erlang.erlang.«-/2_integers»]
      rw [pow10_int _ (by omega)]
      unfold stripKP
      simp
  · rw [decide_eq_false (by exact_mod_cast r0 : ¬ ((a * 10 ^ P % b : Nat) : Int) = 0)]
    simp [r0, atoms]

/-- What `div/2` returns for nonzero coefficients `A` and `B` under precision `P` and mode `m`. -/
def divCode (P : Nat) (m : Mode) (s : Int) (A B : Nat) (e1 e2 : Int) : Int × Nat × Int :=
  if (divAdjP A B).1 * 10 ^ P % (divAdjP A B).2.1 ≠ 0 ∨ (divAdjP A B).2.2 + P < 0 then
    rndC P m s ((divAdjP A B).1 * 10 ^ P / (divAdjP A B).2.1) (e1 - e2 - ((divAdjP A B).2.2 + P))
      (decide ((divAdjP A B).1 * 10 ^ P % (divAdjP A B).2.1 ≠ 0))
  else
    rndCtx P m s ((strip ((divAdjP A B).1 * 10 ^ P / (divAdjP A B).2.1) 0).1 *
        10 ^ ((strip ((divAdjP A B).1 * 10 ^ P / (divAdjP A B).2.1) 0).2 -
          stripKP ((divAdjP A B).1 * 10 ^ P / (divAdjP A B).2.1) (divAdjP A B).2.2 P).toNat)
      (e1 - e2 - ((divAdjP A B).2.2 + P) +
        stripKP ((divAdjP A B).1 * 10 ^ P / (divAdjP A B).2.1) (divAdjP A B).2.2 P) false

theorem quot_digitsP (a b P : Nat) (bpos : 0 < b) (hba : b ≤ a) (hab : a < 10 * b) :
    ndig (a * 10 ^ P / b) = P + 1 := by
  have h1 : 10 ^ P ≤ a * 10 ^ P / b :=
    (Nat.le_div_iff_mul_le bpos).mpr (by rw [Nat.mul_comm (10 ^ P)]; exact Nat.mul_le_mul_right _ hba)
  have h2 : a * 10 ^ P / b < 10 ^ (P + 1) := by
    apply (Nat.div_lt_iff_lt_mul bpos).mpr
    have := Nat.mul_lt_mul_of_pos_right hab (pow10_posA P)
    rw [Nat.pow_succ]
    grind
  exact ndig_eq _ _ (Nat.le_trans (one_le_pow10 P) h1) (by simpa using h1) h2

/-- `context/5` rounds an exact coefficient of more than `P` digits, passed
without signals, as `precision/5` does. -/
theorem ctx5_round_nil_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {G : List String}
    (h : CtxOk E P m (atoms G)) (hP : 1 ≤ P) (s : Int) (c : Nat) (e : Int) (hc : P < ndig c)
    (n1 : -6143 ≤ (rndC P m s c e false).2.2 + P - 1) (n2 : (rndC P m s c e false).2.2 + P - 1 ≤ 6144)
    (env : Environment) :
    ∃ env', Reach env («context/5» D (dec s c e) .nil (boolT false) (.map E) (.integer (ndig c)))
      (decA (rndC P m s c e false)) env' := by
  obtain ⟨ES, hES, hx⟩ := exponent_limits_rnd_any h hP s c e false hc n1 n2
  obtain ⟨PS, hPS, hp⟩ := precision_any s c e (.integer (ndig c)) (Or.inr ⟨rfl, rfl⟩) P m false hc
  obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES (Or.inr hPS) hES
  obtain ⟨env', hr⟩ := handle_error_reach D h hP S hS (decA (rndC P m s c e false)) env
  refine ⟨env', ?_⟩
  have c0 : (c : Int) ≠ 0 := by
    intro h0; have : c = 0 := by omega
    subst this; rw [ndig_zero] at hc; omega
  simp only [boolT_false, Bool.false_eq_true, ite_false] at hp hx
  simp only [«context/5», ck_struct h, dec_keys_coef, Term.atom.injEq, String.reduceEq,
    imp_self, reduceCtorEq, false_and, and_false, forall_const, boolT_false]
  split
  · rename_i heq; simp at heq; omega
  have cond : (decide ((ndig c : Int) ≤ P) && !decide (6144 < e + ndig c - 1) &&
      !decide (e + ndig c - 1 < -6143)) = false := by simp; omega
  simp only [dec_keys3, ck_struct h, rguard_true, rguard_false, isMember_int_bool, isMember_nil_bool,
    String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, coef_length_nat,
    Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», ck_prec h,
    ck_emax h, ck_emin h, ck_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int, not_bool,
    rand_bool]
  rw [cond]
  simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
  exact Reach.bind hr (Reach.ok _ _)

theorem dec_keys_coef_signD (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer s] := id rfl

theorem dec_keys_exp_signD (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "exp", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer e, .integer s] := id rfl

theorem div_reach (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)} {P : Nat} {m : Mode}
    (h : CtxOk E P m .nil) (hP : 1 ≤ P) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int)
    (hA : 0 < A) (hB : 0 < B)
    (n1 : -6143 ≤ (divCode P m (if s1 = s2 then 1 else -1) A B e1 e2).2.2 +
      ndig (divCode P m (if s1 = s2 then 1 else -1) A B e1 e2).2.1 - 1)
    (n2 : (divCode P m (if s1 = s2 then 1 else -1) A B e1 e2).2.2 +
      ndig (divCode P m (if s1 = s2 then 1 else -1) A B e1 e2).2.1 - 1 ≤ 6144)
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env', Reach env («div/2» D (dec s1 A e1) (dec s2 B e2))
      (decA (divCode P m (if s1 = s2 then 1 else -1) A B e1 e2)) env' := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«div/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_signD, dec_keys_exp_signD, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  split
  · rename_i heq; simp at heq; omega
  split
  · rename_i heq; simp at heq; omega
  have a0' : ¬ (A : Int) = 0 := by omega
  obtain ⟨k1, k2, ha, hb, hadj, hba, hab⟩ := divAdjP_props A B hA hB
  have bpos : 0 < (divAdjP A B).2.1 := by rw [hb]; exact Nat.mul_pos hB (Nat.pos_of_ne_zero (by simp))
  have nd := quot_digitsP _ _ P bpos hba hab
  by_cases q : s1 = s2 <;>
    simp only [q, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false, Result.ofExcept_ok, rok_bind,
      a0', bind_assoc, Result.pure_eq_ok] at n1 n2 ⊢ <;>
    rw [ctx_get_bind] <;>
    generalize hsg : (if s1 = s2 then (1 : Int) else -1) = sg at *
  all_goals
    apply Exists.imp (fun _ hr => Reach.get hr)
    rw [henv]
    simp only [div_adjust2_specP, ofExcept_ok_bind, Result.ofExcept_ok, rok_bind, ck_prec h,
      div_calc_specP _ _ _ _ bpos]
    clear hsg
    unfold divCode at n1 n2 ⊢
    generalize (divAdjP A B).1 = a at *
    generalize (divAdjP A B).2.1 = b at *
    generalize (divAdjP A B).2.2 = adj at *
    rw [divCalcP]
    have rnd : ∀ (sg : Int) (st : Bool) (env : Environment),
        -6143 ≤ (rndC P m sg (a * 10 ^ P / b) (e1 - e2 - (adj + P)) st).2.2 +
          ndig (rndC P m sg (a * 10 ^ P / b) (e1 - e2 - (adj + P)) st).2.1 - 1 →
        (rndC P m sg (a * 10 ^ P / b) (e1 - e2 - (adj + P)) st).2.2 +
          ndig (rndC P m sg (a * 10 ^ P / b) (e1 - e2 - (adj + P)) st).2.1 - 1 ≤ 6144 →
        ∃ env', Reach env («context/5» D' (dec sg (a * 10 ^ P / b : Nat) (e1 - e2 - (adj + P)))
          (atoms ["inexact", "rounded"]) (boolT st) (.map E) (.integer (P + 1 : Nat)))
          (decA (rndC P m sg (a * 10 ^ P / b) (e1 - e2 - (adj + P)) st)) env' := by
      intro sg st env m1 m2
      have big : P < ndig (a * 10 ^ P / b) := by omega
      obtain ⟨-, -, hn, -⟩ := rndC_digits P m sg _ (e1 - e2 - (adj + P)) st hP big
      rw [hn] at m1 m2
      exact ctx5_round_any D' (G := []) h hP sg _ _ st _ (Or.inr ⟨by rw [nd], rfl⟩) big m1 m2 env
    by_cases r0 : a * 10 ^ P % b = 0
    · by_cases neg : adj + P < 0
      · simp only [r0, ne_eq, not_true_eq_false, false_or, neg, ite_true, ite_false, Int.natCast_zero,
          decide_false] at n1 n2 ⊢
        simp only [Erlang.erlang.«-/2_integers», Result.ofExcept_ok, rok_bind, cmp_ne, decide_true,
          Bool.not_true]
        have big : P < ndig (a * 10 ^ P / b) := by omega
        rw [rndC_digits P m _ _ _ false hP big |>.2.2.1] at n1 n2
        rw [← nd]
        exact ctx5_round_nil_any D' (G := []) h hP _ _ _ big n1 n2 env
      · simp only [r0, ne_eq, not_true_eq_false, false_or, neg, ite_false, Int.natCast_zero] at n1 n2 ⊢
        simp only [Erlang.erlang.«-/2_integers», Result.ofExcept_ok, rok_bind, cmp_ne, decide_true,
          Bool.not_true]
        have Npos : 0 < a * 10 ^ P / b :=
          Nat.pos_of_ne_zero (fun h0 => by rw [h0, ndig_zero] at nd; omega)
        obtain ⟨k0, hk0, -, -, spos⟩ := strip_spec (a * 10 ^ P / b) 0 Npos
        generalize stripKP (a * 10 ^ P / b) adj P = K at *
        generalize (strip (a * 10 ^ P / b) 0).1 = st at *
        generalize ((strip (a * 10 ^ P / b) 0).2 - K).toNat = j at *
        have cast : ((st : Int) * 10 ^ j) = ((st * 10 ^ j : Nat) : Int) := by simp
        have he : e1 - e2 - (adj + P - K) = e1 - e2 - (adj + P) + K := by omega
        rw [cast, he, ctx5_nil_any D' h]
        exact ctx4_any D' (G := []) h hP _ _ _ false (Nat.mul_ne_zero (by omega) (by simp)) (by simp) n1 n2 env
    · have r0' : decide (((a * 10 ^ P % b : Nat) : Int) = 0) = false := by
        simp only [decide_eq_false_iff_not]; exact_mod_cast r0
      simp only [r0, ne_eq, not_false_eq_true, true_or, ite_true, decide_true] at n1 n2 ⊢
      simp only [Erlang.erlang.«-/2_integers», Result.ofExcept_ok, rok_bind, cmp_ne, r0', Bool.not_false]
      exact rnd _ true env n1 n2

end DecimalLaws
