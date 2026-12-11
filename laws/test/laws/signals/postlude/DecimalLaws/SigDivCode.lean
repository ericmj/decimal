module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Strip
public import DecimalLaws.AnyCtx5
public import DecimalLaws.SigFlags

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The flags the default context records for `Decimal.div/2` of two finite
decimals with nonzero coefficients: `div_adjust/2` scales the coefficients to
the same number of digits, the dividend's at least the divisor's, `div_calc/4`
divides the scaled dividend by the divisor into 35 digits, or fewer when the
quotient is exact, and `context/5` rounds that to 34 digits, recording the
flags `divFl` (`div_flags_reach`). An inexact quotient passes Inexact and
Rounded with a sticky bit (`ctx5_sticky_flags`), and an exact one passes no
signals (`ctx5_nil_flags`, `ctx4_flags`).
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

theorem dec_keys_coef_signD (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer s] := id rfl

theorem dec_keys_exp_signD (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "exp", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer e, .integer s] := id rfl

/-- `div_adjust/2` shifts the dividend by at most one power of ten more than
the divisor has digits over it. -/
theorem divAdjP_adj_le (A B : Nat) : (divAdjP A B).2.2 ≤ (ndig B : Int) - ndig A + 1 := by
  unfold divAdjP
  split
  · split <;> simp <;> omega
  · split <;> simp <;> omega

/-- `context/5` rounds a coefficient of more than 34 digits with a sticky bit
and the signals of an inexact division, and records them in a context without
flags. -/
theorem ctx5_sticky_flags (D : Dispatcher) {E : List (Term × Term)} (h : CtxOk E 34 .half_up (atoms []))
    (s : Int) (c : Nat) (e : Int) (digits : Term) (hd : DigitsArg c digits (ndig c)) (hc : 34 < ndig c)
    (hadj : -6143 ≤ e + ndig c - 1) (n2 : (rndC 34 .half_up s c e true).2.2 + 34 - 1 ≤ 6144)
    (env : Environment) :
    ∃ v env' E', Reach env («context/5» D (dec s c e) (atoms ["inexact", "rounded"]) (boolT true) (.map E) digits)
      v env' ∧ ctxVal env' = .map E' ∧ CtxOk E' 34 .half_up (atoms ["rounded", "inexact"]) := by
  obtain ⟨hs, hc0, hn, he⟩ := rndC_digits 34 .half_up s c e true (by omega) hc
  have n1 : -6143 ≤ (rndC 34 .half_up s c e true).2.2 + 34 - 1 := by
    rcases he with he | ⟨-, -, he⟩ <;> rw [he] <;> omega
  have nt : ¬ ((rndC 34 .half_up s c e true).2.2 + 34 - 1 = -6143 ∧ e + ndig c - 1 < -6143) := by omega
  have hx := exponent_limits_keep_any h (rndC 34 .half_up s c e true).1 (rndC 34 .half_up s c e true).2.1
    (rndC 34 .half_up s c e true).2.2 s c e true hc0 (by push_cast at n1 ⊢; omega) (by push_cast at n2 ⊢; omega) nt
  rw [hs] at hx
  have hx' : «exponent_limits/5» (decA (rndC 34 .half_up s c e true)) (.integer ((34 : Nat) : Int)) (.map E)
      (dec s c e) (boolT true) = .ok (.tuple #[decA (rndC 34 .half_up s c e true), atoms []]) := by
    simp only [decA, hs]; exact hx
  have hp := precision_fl s c e digits hd 34 .half_up true hc
  have hm : «merge_signals/3» (atoms ["inexact", "rounded"])
      (atoms (lostSig (true || decide (c % 10 ^ (ndig c - 34) ≠ 0)))) (atoms []) =
      .ok (atoms ["inexact", "rounded"]) := by
    simp [lostSig, «merge_signals/3», Lynx.Except.guard_ok, Erlang.erlang.«==/2_self», atoms]
  have hr := handle_error_flags D h (by omega) "inexact" ["rounded"] (by simp [okSigs, okSig])
    (decA (rndC 34 .half_up s c e true)) env
  refine ⟨decA (rndC 34 .half_up s c e true), _, _, ?_, ctxVal_put_ok env _, h.put _⟩
  simp only [boolT_true, Mode.name] at hp hx'
  simp only [«context/5», ck_struct h, boolT_true, ck_prec h, ck_round h, Mode.name,
    Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx', hm]
  exact Reach.bind hr (Reach.ok _ _)

/-- `context/5` rounds an exact coefficient of more than 34 digits, passed
without signals, and records the flags of the rounding in a context without
flags. -/
theorem ctx5_nil_flags (D : Dispatcher) {E : List (Term × Term)} (h : CtxOk E 34 .half_up (atoms []))
    (s : Int) (c : Nat) (e : Int) (hc : 34 < ndig c) (hadj : -6143 ≤ e + ndig c - 1)
    (n2 : (rndC 34 .half_up s c e false).2.2 + 34 - 1 ≤ 6144) (env : Environment) :
    ∃ v env' E', Reach env («context/5» D (dec s c e) .nil (boolT false) (.map E) (.integer (ndig c)))
      v env' ∧ ctxVal env' = .map E' ∧ CtxOk E' 34 .half_up (atoms (flagsC c false)) := by
  obtain ⟨hs, hc0, hn, he⟩ := rndC_digits 34 .half_up s c e false (by omega) hc
  have n1 : -6143 ≤ (rndC 34 .half_up s c e false).2.2 + 34 - 1 := by
    rcases he with he | ⟨-, -, he⟩ <;> rw [he] <;> omega
  have nt : ¬ ((rndC 34 .half_up s c e false).2.2 + 34 - 1 = -6143 ∧ e + ndig c - 1 < -6143) := by omega
  have hx := exponent_limits_keep_any h (rndC 34 .half_up s c e false).1 (rndC 34 .half_up s c e false).2.1
    (rndC 34 .half_up s c e false).2.2 s c e false hc0 (by push_cast at n1 ⊢; omega) (by push_cast at n2 ⊢; omega)
    nt
  rw [hs] at hx
  have hx' : «exponent_limits/5» (decA (rndC 34 .half_up s c e false)) (.integer ((34 : Nat) : Int)) (.map E)
      (dec s c e) (boolT false) = .ok (.tuple #[decA (rndC 34 .half_up s c e false), atoms []]) := by
    simp only [decA, hs]; exact hx
  have fl : flagsC c false = lostSig (false || decide (c % 10 ^ (ndig c - 34) ≠ 0)) := by simp [flagsC, hc]
  rw [fl]
  generalize hl : (false || decide (c % 10 ^ (ndig c - 34) ≠ 0)) = l
  have hm := merge_lost l
  obtain ⟨a, L, hS⟩ : ∃ a L, (if l then ["rounded", "inexact"] else ["rounded"]) = a :: L := by
    cases l
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  have hok := okSigs_merged l
  have hrec := recF_lost l
  rw [hS] at hm hok hrec
  have hr := handle_error_flags D h (by omega) a L hok (decA (rndC 34 .half_up s c e false)) env
  rw [hrec] at hr
  refine ⟨decA (rndC 34 .half_up s c e false), _, _, ?_, ctxVal_put_ok env _, h.put _⟩
  have c0' : (c : Int) ≠ 0 := by
    intro h0; have : c = 0 := by omega
    subst this; rw [ndig_zero] at hc; omega
  have hp := precision_fl s c e (.integer (ndig c)) (Or.inr ⟨rfl, rfl⟩) 34 .half_up false hc
  rw [hl] at hp
  simp only [«context/5», ck_struct h, dec_keys_coef, Term.atom.injEq, String.reduceEq,
    imp_self, reduceCtorEq, false_and, and_false, forall_const, boolT_false]
  split
  · rename_i heq; simp at heq; omega
  have cond : (decide ((ndig c : Int) ≤ ((34 : Nat) : Int)) && !decide (6144 < e + ndig c - 1) &&
      !decide (e + ndig c - 1 < -6143)) = false := by simp; omega
  simp only [dec_keys3, ck_struct h, rguard_true, rguard_false, isMember_int_bool, isMember_nil_bool,
    String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, coef_length_nat,
    Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», ck_prec h,
    ck_emax h, ck_emin h, ck_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int, not_bool,
    rand_bool]
  rw [cond]
  simp only [boolT_false, Mode.name] at hp hx'
  simp only [boolT_false, Mode.name, hp, ofExcept_ok_bind, hx', hm]
  exact Reach.bind hr (Reach.ok _ _)

/-- The flags `div/2` records in a context without flags for nonzero
coefficients `A` and `B`, before sorting. -/
def divFl (A B : Nat) : List String :=
  if (divAdjP A B).1 * 10 ^ 34 % (divAdjP A B).2.1 ≠ 0 then ["rounded", "inexact"]
  else if (divAdjP A B).2.2 + 34 < 0 then flagsC ((divAdjP A B).1 * 10 ^ 34 / (divAdjP A B).2.1) false
  else flagsC ((strip ((divAdjP A B).1 * 10 ^ 34 / (divAdjP A B).2.1) 0).1 *
      10 ^ ((strip ((divAdjP A B).1 * 10 ^ 34 / (divAdjP A B).2.1) 0).2 -
        stripKP ((divAdjP A B).1 * 10 ^ 34 / (divAdjP A B).2.1) (divAdjP A B).2.2 34).toNat) false

theorem reach_get_flags {f : Environment → Result Term} {env : Environment} {F : List String}
    (h : ∃ v env' E', Reach env (f env) v env' ∧ ctxVal env' = .map E' ∧ CtxOk E' 34 .half_up (atoms F)) :
    ∃ v env' E', Reach env (Result.get f) v env' ∧ ctxVal env' = .map E' ∧ CtxOk E' 34 .half_up (atoms F) := by
  obtain ⟨v, env', E', hr, he, hE⟩ := h
  exact ⟨v, env', E', Reach.get hr, he, hE⟩

theorem div_flags_reach (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)}
    (h : CtxOk E 34 .half_up (atoms [])) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int)
    (hA : 0 < A) (hB : 0 < B) (lo : -6143 ≤ e1 - e2 - (divAdjP A B).2.2) (hi : e1 - e2 - (divAdjP A B).2.2 < 6144)
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ v env' E', Reach env («div/2» D (dec s1 A e1) (dec s2 B e2)) v env' ∧ ctxVal env' = .map E' ∧
      CtxOk E' 34 .half_up (atoms (divFl A B)) := by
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
  have nd := quot_digitsP _ _ 34 bpos hba hab
  by_cases q : s1 = s2 <;>
    simp only [q, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false, Result.ofExcept_ok, rok_bind,
      a0', bind_assoc, Result.pure_eq_ok] <;>
    rw [ctx_get_bind]
  all_goals
    apply reach_get_flags
    rw [henv]
    simp only [div_adjust2_specP, ofExcept_ok_bind, Result.ofExcept_ok, rok_bind, ck_prec h,
      div_calc_specP _ _ _ _ bpos]
    unfold divFl
    generalize (divAdjP A B).1 = a at *
    generalize (divAdjP A B).2.1 = b at *
    generalize (divAdjP A B).2.2 = adj at *
    rw [divCalcP]
    have c34 : ((34 : Nat) : Int) = 34 := rfl
    simp only [c34]
    generalize 10 ^ 34 = T at *
    have big : 34 < ndig (a * T / b) := by omega
    have n2 : ∀ (sg : Int) (st : Bool),
        (rndC 34 .half_up sg (a * T / b) (e1 - e2 - (adj + 34)) st).2.2 + 34 - 1 ≤ 6144 := by
      intro sg st
      obtain ⟨-, -, -, he⟩ := rndC_digits 34 .half_up sg _ (e1 - e2 - (adj + 34)) st (by omega) big
      have d1 : ((ndig (a * T / b) - 34 : Nat) : Int) = 1 := by omega
      rcases he with he | ⟨-, -, he⟩ <;> rw [he, d1] <;> omega
    have hadj' : -6143 ≤ e1 - e2 - (adj + 34) + ndig (a * T / b) - 1 := by omega
    by_cases r0 : a * T % b = 0
    · by_cases neg : adj + 34 < 0
      · simp only [r0, ne_eq, not_true_eq_false, neg, ite_true, ite_false]
        simp only [Erlang.erlang.«-/2_integers», Result.ofExcept_ok, rok_bind, cmp_ne, Int.natCast_zero,
          decide_true, Bool.not_true]
        rw [← nd]
        exact ctx5_nil_flags D' h _ _ _ big hadj' (n2 _ false) env
      · simp only [r0, ne_eq, not_true_eq_false, neg, ite_false]
        simp only [Erlang.erlang.«-/2_integers», Result.ofExcept_ok, rok_bind, cmp_ne, Int.natCast_zero,
          decide_true, Bool.not_true]
        have Npos : 0 < a * T / b :=
          Nat.pos_of_ne_zero (fun h0 => by rw [h0, ndig_zero] at nd; omega)
        obtain ⟨k0, hk0, hk0e, -, spos⟩ := strip_spec (a * T / b) 0 Npos
        have hK : stripKP (a * T / b) adj 34 ≤ (strip (a * T / b) 0).2 ∧
            0 ≤ stripKP (a * T / b) adj 34 := by
          unfold stripKP; omega
        rw [hk0e] at hK ⊢
        simp only [Int.zero_add] at hK ⊢
        generalize stripKP (a * T / b) adj 34 = K at *
        generalize (strip (a * T / b) 0).2 = z at *
        subst hk0e
        obtain ⟨j, hj⟩ : ∃ j : Nat, (((k0 : Int) - K).toNat) = j := ⟨_, rfl⟩
        rw [hj]
        generalize (strip (a * T / b) 0).1 = st at *
        have nst : ndig (st * 10 ^ j) + K = 35 := by
          rw [ndig_mul st j spos]
          have := ndig_mul st k0 spos
          rw [← hk0] at this
          omega
        have cast : ((st : Int) * 10 ^ j) = ((st * 10 ^ j : Nat) : Int) := by simp
        have he : e1 - e2 - (adj + 34 - K) = e1 - e2 - (adj + 34) + K := by omega
        rw [cast, he, ctx5_nil_any D' h]
        refine ctx4_flags D' h _ _ _ false (Nat.mul_ne_zero (by omega) (by simp)) (by simp) (by omega) ?_ env henv
        unfold rndCtx
        split
        · rename_i bg
          obtain ⟨-, -, hn, he'⟩ := rndC_digits 34 .half_up _ (st * 10 ^ j) (e1 - e2 - (adj + 34) + K) false
            (by omega) bg
          rw [hn]
          have d1 : ((ndig (st * 10 ^ j) - 34 : Nat) : Int) = 1 := by omega
          rcases he' with he' | ⟨-, -, he'⟩ <;> rw [he', d1] <;> omega
        · simp only; omega
    · have r0' : decide (((a * T % b : Nat) : Int) = 0) = false := by
        simp only [decide_eq_false_iff_not]; exact_mod_cast r0
      simp only [r0, ne_eq, not_false_eq_true, ite_true]
      simp only [Erlang.erlang.«-/2_integers», Result.ofExcept_ok, rok_bind, cmp_ne, r0', Bool.not_false]
      exact ctx5_sticky_flags D' h _ _ _ _ (Or.inr ⟨by rw [nd], rfl⟩) big hadj' (n2 _ true) env

end DecimalLaws
