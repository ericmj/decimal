module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Pure
public import DecimalLaws.Digits

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`integer_division/6` in a context of any precision `P`. With the operands
aligned at the smaller exponent, `N = A * 10 ^ p` divided by `D = B * 10 ^ q`,
an integer quotient `N / D` below `10 ^ P` is what it returns: `:zero` when it
is zero (`intdivP`). `div_adjust/4` scales the coefficients to the same number
of digits, the dividend's at least the divisor's (`divAdjP_props`), and each
digit-count test it makes before dividing either finds a zero quotient or
leaves the quotient of the scaled coefficients, which is `N / D`; the tests for
one too large never hold for a quotient below `10 ^ P`.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem pow_posP (n : Nat) : 0 < 10 ^ n := Nat.pow_pos (by omega)

/-- The coefficients `div_adjust/4` aligns and the power of ten it shifts them by. -/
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
    have ap : 0 < A * 10 ^ (ndig B - ndig A) := Nat.mul_pos hA (pow_posP _)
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
    have bp : 0 < B * 10 ^ (ndig A - ndig B) := Nat.mul_pos hB (pow_posP _)
    simp only [le, ite_false]
    by_cases lt : A < B * 10 ^ (ndig A - ndig B)
    · simp only [lt, ite_true]
      refine ⟨1, ndig A - ndig B, by simp, rfl, by omega, ?_, by omega⟩
      have := same_digitsP (B * 10 ^ (ndig A - ndig B)) A hA (by omega)
      omega
    · simp only [lt, ite_false]
      refine ⟨0, ndig A - ndig B, by simp, rfl, by omega, by omega, ?_⟩
      exact same_digitsP A _ bp (by omega)

/-- Floor division is unchanged by scaling a fraction to an equal one. -/
theorem div_crossP (x b N D : Nat) (hb : 0 < b) (hD : 0 < D) (h : x * D = N * b) : x / b = N / D := by
  rw [← Nat.mul_div_mul_right x b hD, h, Nat.mul_comm b D, Nat.mul_div_mul_right N D hb]

theorem gap_negP (A B p q : Nat) (hB0 : 0 < B) (h : p + ndig A < q + ndig B) :
    A * 10 ^ p < B * 10 ^ q := by
  have l1 := ndig_lt A
  have l2 := ndig_le B hB0
  have := ndig_pos B
  calc A * 10 ^ p < 10 ^ ndig A * 10 ^ p := Nat.mul_lt_mul_of_pos_right l1 (pow_posP _)
    _ = 10 ^ (ndig A + p) := (Nat.pow_add _ _ _).symm
    _ ≤ 10 ^ (ndig B - 1 + q) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 10 ^ (ndig B - 1) * 10 ^ q := Nat.pow_add _ _ _
    _ ≤ B * 10 ^ q := Nat.mul_le_mul_right _ l2

theorem gap_bigP (A B p q P : Nat) (hA0 : 0 < A) (h : q + ndig B + P + 1 < p + ndig A) :
    B * 10 ^ q * 10 ^ P < A * 10 ^ p := by
  have l1 := ndig_le A hA0
  have l2 := ndig_lt B
  have := ndig_pos A
  calc B * 10 ^ q * 10 ^ P < 10 ^ ndig B * 10 ^ q * 10 ^ P :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right l2 (pow_posP _)) (pow_posP _)
    _ = 10 ^ (ndig B + q + P) := by rw [Nat.pow_add, Nat.pow_add]
    _ ≤ 10 ^ (ndig A - 1 + p) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 10 ^ (ndig A - 1) * 10 ^ p := Nat.pow_add _ _ _
    _ ≤ A * 10 ^ p := Nat.mul_le_mul_right _ l1

theorem dig_le0P (A B p q k1 k2 : Nat) (hab : A * 10 ^ k1 < 10 * (B * 10 ^ k2)) (h : p + k2 + 1 ≤ q + k1) :
    A * 10 ^ p < B * 10 ^ q := by
  have h1 : A * 10 ^ p * 10 ^ k1 < B * 10 ^ q * 10 ^ k1 :=
    calc A * 10 ^ p * 10 ^ k1 = A * 10 ^ k1 * 10 ^ p := by grind
      _ < 10 * (B * 10 ^ k2) * 10 ^ p := Nat.mul_lt_mul_of_pos_right hab (pow_posP _)
      _ = B * 10 ^ (p + k2 + 1) := by rw [Nat.pow_succ, Nat.pow_add]; grind
      _ ≤ B * 10 ^ (q + k1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
      _ = B * 10 ^ q * 10 ^ k1 := by rw [Nat.pow_add, Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem dig_bigP (A B p q k1 k2 P : Nat) (hB0 : 0 < B) (hba : B * 10 ^ k2 ≤ A * 10 ^ k1)
    (h : q + k1 + P + 1 ≤ p + k2) : B * 10 ^ q * 10 ^ P < A * 10 ^ p := by
  have h1 : B * 10 ^ q * 10 ^ P * 10 ^ k1 < A * 10 ^ p * 10 ^ k1 :=
    calc B * 10 ^ q * 10 ^ P * 10 ^ k1 < B * 10 ^ q * 10 ^ P * 10 ^ k1 * 10 := by
          have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB0 (pow_posP q)) (pow_posP P)) (pow_posP k1)
          generalize B * 10 ^ q * 10 ^ P * 10 ^ k1 = X at *
          omega
      _ = B * 10 ^ (q + k1 + P + 1) := by
          rw [show q + k1 + P + 1 = q + P + k1 + 1 by omega, Nat.pow_succ, Nat.pow_add, Nat.pow_add]; grind
      _ ≤ B * 10 ^ (p + k2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
      _ = B * 10 ^ k2 * 10 ^ p := by rw [Nat.pow_add]; grind
      _ ≤ A * 10 ^ k1 * 10 ^ p := Nat.mul_le_mul_right _ hba
      _ = A * 10 ^ p * 10 ^ k1 := by grind
  exact Nat.lt_of_mul_lt_mul_right h1

theorem dig_okP (A B p q k1 k2 j : Nat) (hB0 : 0 < B) (hba : B * 10 ^ k2 ≤ A * 10 ^ k1)
    (h : p + k2 = q + k1 + j) :
    A * 10 ^ k1 * 10 ^ j / (B * 10 ^ k2) = A * 10 ^ p / (B * 10 ^ q) ∧
      1 ≤ A * 10 ^ k1 * 10 ^ j / (B * 10 ^ k2) := by
  have bp : 0 < B * 10 ^ k2 := Nat.mul_pos hB0 (pow_posP _)
  refine ⟨div_crossP _ _ _ _ bp (Nat.mul_pos hB0 (pow_posP _)) ?_, ?_⟩
  · have e : 10 ^ (k1 + j + q) = 10 ^ (p + k2) := by rw [h]; congr 1; omega
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_add] at e
    grind
  · apply (Nat.le_div_iff_mul_le bp).mpr
    rw [Nat.one_mul]
    exact Nat.le_trans hba (Nat.le_mul_of_pos_right _ (pow_posP _))

theorem tryWith_okP (v : Term) (f : Term → Except Exception Term) (g : Exception → Except Exception Term) :
    Lynx.Except.tryWith (.ok v) f g = f v := id rfl

theorem and_boolP (a b : Bool) : Erlang.erlang.«and/2» (boolT a) (boolT b) = .ok (boolT (a && b)) := by
  cases a <;> cases b <;> rfl

theorem strict_boolP (b : Bool) : Erlang.erlang.«=:=/2» (boolT b) (.atom "true") = .ok (boolT b) := by
  cases b <;> rfl

theorem ite_boolTP (c : Prop) [Decidable c] : (if c then Term.true else Term.false) = boolT (decide c) := by
  by_cases h : c <;> simp [h]

theorem guard_boolP {α : Type} (b : Bool) (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (boolT b)) body next = if b then body () else next () := by
  cases b <;> rfl

/-- `integer_division/6` in precision `P` on operands whose integer quotient is
below `10 ^ P`: the quotient `N / D` of the operands aligned at the smaller
exponent, and `:zero` when that is zero. -/
theorem intdivP (s : Int) (A : Nat) (e1 : Int) (B : Nat) (e2 : Int) (P p q : Nat) (hB0 : 0 < B)
    (hp : e1 - min e1 e2 = p) (hq : e2 - min e1 e2 = q) (fits : A * 10 ^ p / (B * 10 ^ q) < 10 ^ P) :
    «integer_division/6» (.integer s) (.integer A) (.integer e1) (.integer B) (.integer e2) (.integer P) =
      .ok (if A * 10 ^ p / (B * 10 ^ q) = 0 then .atom "zero"
        else .tuple #[.atom "ok", dec s ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) 0]) := by
  have Dp : 0 < B * 10 ^ q := Nat.mul_pos hB0 (pow_posP _)
  have qz : A * 10 ^ p / (B * 10 ^ q) = 0 ↔ A * 10 ^ p < B * 10 ^ q := Nat.div_eq_zero_iff_lt Dp
  have fits' : A * 10 ^ p < B * 10 ^ q * 10 ^ P := by
    have := (Nat.div_lt_iff_lt_mul Dp).mp fits
    rw [Nat.mul_comm (10 ^ P)] at this
    exact this
  rw [«integer_division/6».eq_def]
  by_cases z : A = 0
  · subst z
    simp [show 0 * 10 ^ p / (B * 10 ^ q) = 0 by simp]
  split
  · rename_i heq; simp at heq; omega
  simp only [Erlang.erlang.«=:=/2_integers», cmp_lt, Lynx.Except.ok_bind, ite_boolTP, and_boolP, andAlso_bool,
    strict_boolP, tryWith_okP, guard_boolP, coef_length_nat, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    cmp_gt, cmp_le, Lynx.Except.pure_eq_ok]
  by_cases c2 : (decide (e2 = e1) && decide ((A : Int) < B)) = true
  · rw [ite_eq_left c2]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
    obtain ⟨rfl, lt⟩ := c2
    have p0 : p = 0 := by omega
    have q0 : q = 0 := by omega
    subst p0 q0
    rw [ite_eq_left (qz.mpr (by simp; omega))]
  rw [ite_eq_right c2]
  by_cases c3 : (decide (e2 = e1) && (decide ((A : Int) < 1000000000) && decide ((B : Int) < 1000000000))) = true
  · rw [ite_eq_left c3]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c2 c3
    obtain ⟨rfl, -, -⟩ := c3
    have p0 : p = 0 := by omega
    have q0 : q = 0 := by omega
    subst p0 q0
    have ge : ¬ A < B := fun h => c2 ⟨rfl, by omega⟩
    have nz : ¬ A * 10 ^ 0 / (B * 10 ^ 0) = 0 := fun h => ge (by simpa using qz.mp h)
    rw [div_nat _ _ (by omega)]
    simp only [Nat.pow_zero, Nat.mul_one] at nz fits ⊢
    have nz' : ¬ ((A / B : Nat) : Int) = 0 := by exact_mod_cast nz
    have big : ¬ (10 : Int) ^ P ≤ ((A / B : Nat) : Int) := by exact_mod_cast Nat.not_le.mpr fits
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«==/2_integers», ite_eq_right nz', Term.false, pow10_nat,
      cmp_ge, big, decide_false, Bool.and_false, boolT_false, Lynx.Except.andAlso_false, ite_eq_right nz]
    rw [show (Term.atom "false" : Term) = boolT false from rfl, andAlso_bool, Bool.and_false, boolT_false]
    rfl
  rw [ite_eq_right c3]
  have hem : e1 - e2 = (p : Int) - q := by omega
  by_cases g0 : p + ndig A < q + ndig B
  · rw [decide_eq_true (by omega : e1 + ↑(ndig A) - (e2 + ↑(ndig B)) < 0), boolT_true]
    simp only []
    rw [ite_eq_left (qz.mpr (gap_negP A B p q hB0 g0))]
  rw [decide_eq_false (by omega : ¬ (e1 + ↑(ndig A) - (e2 + ↑(ndig B)) < 0)), boolT_false]
  simp only []
  by_cases gb : q + ndig B + P + 1 < p + ndig A
  · exact absurd fits' (Nat.not_lt.mpr (Nat.le_of_lt (gap_bigP A B p q P (by omega) gb)))
  rw [decide_eq_false (by omega : ¬ ((P : Int) + 1 < e1 + ↑(ndig A) - (e2 + ↑(ndig B)))), boolT_false]
  simp only []
  simp only [div_adjust4_specP, Lynx.Except.ok_bind]
  obtain ⟨k1, k2, ha, hb, hadj, hba, hab⟩ := divAdjP_props A B (by omega) hB0
  rw [ha, hb, hadj] at *
  simp only [Erlang.erlang.«-/2_integers», Erlang.erlang.«+/2_integers», cmp_le, cmp_gt, Lynx.Except.ok_bind]
  by_cases d0 : p + k2 + 1 ≤ q + k1
  · rw [decide_eq_true (by omega : e1 - e2 - ((k1 : Int) - k2) + 1 ≤ 0), boolT_true]
    simp only []
    rw [ite_eq_left (qz.mpr (dig_le0P A B p q k1 k2 hab d0))]
  rw [decide_eq_false (by omega : ¬ (e1 - e2 - ((k1 : Int) - k2) + 1 ≤ 0)), boolT_false]
  simp only []
  by_cases dP : q + k1 + P + 1 ≤ p + k2
  · exfalso; have := dig_bigP A B p q k1 k2 P hB0 hba dP; omega
  rw [decide_eq_false (by omega : ¬ ((P : Int) + 1 < e1 - e2 - ((k1 : Int) - k2) + 1)), boolT_false]
  simp only []
  obtain ⟨j, hj⟩ : ∃ j : Nat, p + k2 = q + k1 + j := ⟨p + k2 - (q + k1), by omega⟩
  obtain ⟨eq, one⟩ := dig_okP A B p q k1 k2 j hB0 hba hj
  have cast : ((A * 10 ^ k1 : Nat) : Int) * 10 ^ j = ((A * 10 ^ k1 * 10 ^ j : Nat) : Int) := by simp
  rw [show e1 - e2 - ((k1 : Int) - k2) + 1 - 1 = (j : Int) by omega, pow10_nat]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», cast]
  have qn : ¬ A * 10 ^ p / (B * 10 ^ q) = 0 := by omega
  rw [div_nat _ _ (Nat.ne_of_gt (Nat.mul_pos hB0 (pow_posP _))), eq, Lynx.Except.ok_bind, pow10_nat,
    Lynx.Except.ok_bind, cmp_ge, decide_eq_false (by exact_mod_cast Nat.not_le.mpr fits :
      ¬ ((10 : Int) ^ P ≤ ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int))),
    boolT_false, ite_eq_right qn, Lynx.Except.ok_bind]
  rfl

end DecimalLaws
