module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Pure
public import DecimalLaws.DivCalc
public import DecimalLaws.DivIntPure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`integer_division/6` in the default precision on operands whose integer
quotient has at most 34 digits: it is `N / D`, the quotient of the operands
aligned at the smaller exponent, and `:zero` when that is zero.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem tryWith_ok' (v : Term) (f : Term → Except Exception Term) (g : Exception → Except Exception Term) :
    Lynx.Except.tryWith (.ok v) f g = f v := id rfl

theorem and_bool (a b : Bool) : Erlang.erlang.«and/2» (boolT a) (boolT b) = .ok (boolT (a && b)) := by
  cases a <;> cases b <;> rfl

theorem strict_bool (b : Bool) : Erlang.erlang.«=:=/2» (boolT b) (.atom "true") = .ok (boolT b) := by
  cases b <;> rfl

theorem ite_boolT (c : Prop) [Decidable c] : (if c then Term.true else Term.false) = boolT (decide c) := by
  by_cases h : c <;> simp [h]

theorem guard_bool {α : Type} (b : Bool) (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (boolT b)) body next = if b then body () else next () := by
  cases b <;> rfl

theorem intdiv_gen (s : Int) (A : Nat) (e1 : Int) (B : Nat) (e2 : Int) (p q : Nat)
    (hA : A < 10 ^ 34) (hB0 : 0 < B) (hB : B < 10 ^ 34) (hp : e1 - min e1 e2 = p) (hq : e2 - min e1 e2 = q)
    (fits : A * 10 ^ p < B * 10 ^ q * 10 ^ 34) :
    «integer_division/6» (.integer s) (.integer A) (.integer e1) (.integer B) (.integer e2) (.integer 34) =
      .ok (if A * 10 ^ p / (B * 10 ^ q) = 0 then .atom "zero"
        else .tuple #[.atom "ok", dec s ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) 0]) := by
  have Dp : 0 < B * 10 ^ q := Nat.mul_pos hB0 (pow_pos10 _)
  have qz : A * 10 ^ p / (B * 10 ^ q) = 0 ↔ A * 10 ^ p < B * 10 ^ q := Nat.div_eq_zero_iff_lt Dp
  rw [«integer_division/6».eq_def]
  by_cases z : A = 0
  · subst z
    simp [show 0 * 10 ^ p / (B * 10 ^ q) = 0 by simp]
  split
  · rename_i heq; simp at heq; omega
  simp only [Erlang.erlang.«=:=/2_integers», cmp_lt, Lynx.Except.ok_bind, ite_boolT, and_bool, andAlso_bool,
    strict_bool, tryWith_ok', guard_bool, coef_length_nat, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    cmp_gt, cmp_le, Lynx.Except.pure_eq_ok]
  have Qlt : A * 10 ^ p / (B * 10 ^ q) < 10 ^ 34 := (Nat.div_lt_iff_lt_mul Dp).mpr (by grind)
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
    simp only [Nat.pow_zero, Nat.mul_one] at nz ⊢
    have nz' : ¬ ((A / B : Nat) : Int) = 0 := by exact_mod_cast nz
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«==/2_integers», ite_eq_right nz', Term.false,
      show decide ((34 : Int) < 9) = false by decide, boolT_false, Lynx.Except.andAlso_false, ite_eq_right nz]
  rw [ite_eq_right c3]
  have hem : e1 - e2 = (p : Int) - q := by omega
  by_cases g0 : p + ndig A < q + ndig B
  · rw [decide_eq_true (by omega : e1 + ↑(ndig A) - (e2 + ↑(ndig B)) < 0), boolT_true]
    simp only []
    rw [ite_eq_left (qz.mpr (gap_neg A B p q hB0 g0))]
  rw [decide_eq_false (by omega : ¬ (e1 + ↑(ndig A) - (e2 + ↑(ndig B)) < 0)), boolT_false]
  simp only []
  by_cases gb : q + ndig B + 35 < p + ndig A
  · exact absurd fits (Nat.not_lt.mpr (Nat.le_of_lt (gap_big A B p q (by omega) gb)))
  rw [decide_eq_false (by omega : ¬ ((34 : Int) + 1 < e1 + ↑(ndig A) - (e2 + ↑(ndig B)))), boolT_false]
  simp only []
  simp only [div_adjust4_spec, Lynx.Except.ok_bind]
  obtain ⟨k1, k2, ha, hb, hadj, hba, hab, -, -⟩ := divAdj_props A B (by omega) hB0 hA hB
  rw [ha, hb, hadj] at *
  simp only [Erlang.erlang.«-/2_integers», Erlang.erlang.«+/2_integers», cmp_le, cmp_gt, Lynx.Except.ok_bind]
  by_cases d0 : p + k2 + 1 ≤ q + k1
  · rw [decide_eq_true (by omega : e1 - e2 - ((k1 : Int) - k2) + 1 ≤ 0), boolT_true]
    simp only []
    rw [ite_eq_left (qz.mpr (dig_le0 A B p q k1 k2 hab d0))]
  rw [decide_eq_false (by omega : ¬ (e1 - e2 - ((k1 : Int) - k2) + 1 ≤ 0)), boolT_false]
  simp only []
  by_cases d35 : q + k1 + 35 ≤ p + k2
  · exfalso; have := dig_big A B p q k1 k2 hB0 hba d35; omega
  rw [decide_eq_false (by omega : ¬ ((34 : Int) + 1 < e1 - e2 - ((k1 : Int) - k2) + 1)), boolT_false]
  simp only []
  obtain ⟨j, hj⟩ : ∃ j : Nat, p + k2 = q + k1 + j := ⟨p + k2 - (q + k1), by omega⟩
  obtain ⟨eq, one⟩ := dig_ok A B p q k1 k2 j hB0 hba hj
  have cast : ((A * 10 ^ k1 : Nat) : Int) * 10 ^ j = ((A * 10 ^ k1 * 10 ^ j : Nat) : Int) := by simp
  rw [show e1 - e2 - ((k1 : Int) - k2) + 1 - 1 = (j : Int) by omega, pow10_nat]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», cast]
  have p34 : «pow10/1» (.integer 34) = .ok (.integer (10 ^ 34)) := pow10_nat 34
  have qn : ¬ A * 10 ^ p / (B * 10 ^ q) = 0 := by omega
  rw [div_nat _ _ (Nat.ne_of_gt (Nat.mul_pos hB0 (pow_pos10 _))), eq, Lynx.Except.ok_bind, p34,
    Lynx.Except.ok_bind, cmp_ge, decide_eq_false (by omega : ¬ ((10 : Int) ^ 34 ≤ ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int))),
    boolT_false, ite_eq_right qn, Lynx.Except.ok_bind]
  rfl

end DecimalLaws
