module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SqrtLawsTest
public import Elixir.DecimalLaws
public import DecimalLaws.Common
public import DecimalLaws.Pure
public import DecimalLaws.Ctx
public import DecimalLaws.Pow10
public import DecimalLaws.SqrtSpecial
public import DecimalLaws.SqrtCode

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The checks of the laws on a root `Q * 10 ^ E` of `c * 10 ^ e`: given the
operand as `N`, scaled by `100 ^ j` against the square of the root
(`RootGood`), `correctly_rooted?/2` holds (`cr_true`), and `exact_flags?/2`
accepts no flags for an exact root and `:inexact` and `:rounded` otherwise
(`ef_true`).
-/

namespace DecimalLaws

open Elixir.Decimal.SqrtLawsTest

/-- `N` is the operand `c * 10 ^ e` at the scale where `Q * 10 ^ j` is the
root `Q * 10 ^ E`: equal to `Q * Q` for an exact root at the preferred
exponent, and otherwise within half a unit of `Q` in root with 34 digits. -/
def RootGood (Q : Nat) (E : Int) (c : Nat) (e : Int) : Prop :=
  1 ≤ Q ∧ Q < 10 ^ 34 ∧ ∃ a b j N : Nat, c * 10 ^ a = N * 10 ^ b ∧ e + b = 2 * (E - j) + a ∧
    ((j = 0 ∧ N = Q * Q ∧ E = e / 2) ∨
      ((2 * Q - 1) * (2 * Q - 1) * 100 ^ j ≤ 4 * N ∧ 4 * N < (2 * Q + 1) * (2 * Q + 1) * 100 ^ j ∧
        ¬ (Q * Q * 100 ^ j = N) ∧ 10 ^ 33 ≤ Q))

theorem cr_nat (c N A B u w j : Nat) (K : c * 10 ^ u * 100 ^ j = N * 10 ^ w) :
    (A * 100 ^ j ≤ 4 * N → A * 10 ^ w ≤ 4 * c * 10 ^ u) ∧
    (4 * N < B * 100 ^ j → 4 * c * 10 ^ u < B * 10 ^ w) ∧
    (A * 10 ^ w = c * 10 ^ u ↔ A * 100 ^ j = N) := by
  have pH : 0 < 100 ^ j := Nat.pow_pos (by omega)
  have pW : 0 < 10 ^ w := Nat.pow_pos (by omega)
  generalize 10 ^ u = U at *
  generalize 10 ^ w = W at *
  generalize 100 ^ j = H at *
  refine ⟨fun h => ?_, fun h => ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := Nat.mul_le_mul_right W h
    apply Nat.le_of_mul_le_mul_right _ pH
    have e1 : A * W * H = A * H * W := by grind
    have e2 : 4 * c * U * H = 4 * N * W := by grind
    omega
  · have := Nat.mul_lt_mul_of_pos_right h pW
    apply Nat.lt_of_mul_lt_mul_right (a := H)
    have e1 : B * W * H = B * H * W := by grind
    have e2 : 4 * c * U * H = 4 * N * W := by grind
    omega
  · apply Nat.eq_of_mul_eq_mul_right pW
    have e1 : A * H * W = A * W * H := by grind
    rw [e1, h, K]
  · apply Nat.eq_of_mul_eq_mul_right pH
    have e1 : A * W * H = A * H * W := by grind
    rw [e1, h, ← K]

theorem cr_true (Q : Nat) (E : Int) (c : Nat) (e : Int) (h : RootGood Q E c e) :
    «correctly_rooted?/2» (dec 1 Q E) (.tuple #[.integer 1, .integer c, .integer e]) = .ok Term.true := by
  obtain ⟨Q1, hQ, a, b, j, N, hx, hE, hc⟩ := h
  simp only [«correctly_rooted?/2», dec_keys4, Erlang.erlang.«*/2_integers», min_int, Lynx.Except.ok_bind,
    Erlang.erlang.«-/2_integers»]
  obtain ⟨u, hu⟩ : ∃ u : Nat, e - min e (2 * E) = u := ⟨(e - min e (2 * E)).toNat, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : Nat, 2 * E - min e (2 * E) = w := ⟨(2 * E - min e (2 * E)).toNat, by omega⟩
  have K : c * 10 ^ u * 100 ^ j = N * 10 ^ w := by
    have hp : u + 2 * j + b = w + a := by omega
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < 10) (n := a))
    have h100 : (100 : Nat) ^ j = 10 ^ (2 * j) := by rw [Nat.pow_mul]
    rw [h100]
    calc c * 10 ^ u * 10 ^ (2 * j) * 10 ^ a = c * 10 ^ a * (10 ^ u * 10 ^ (2 * j)) := by grind
      _ = N * 10 ^ b * 10 ^ (u + 2 * j) := by rw [hx, Nat.pow_add]
      _ = N * 10 ^ (w + a) := by rw [Nat.mul_assoc, ← Nat.pow_add, show b + (u + 2 * j) = w + a by omega]
      _ = N * 10 ^ w * 10 ^ a := by rw [Nat.pow_add, Nat.mul_assoc]
  obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, 2 * Q = q1 + 1 := ⟨2 * Q - 1, by omega⟩
  have c1 : (2 * (Q : Int) - 1) = (q1 : Int) := by omega
  have c2 : (2 * (Q : Int) + 1) = ((q1 + 2 : Nat) : Int) := by omega
  obtain ⟨f1, f2, f3⟩ := cr_nat c N (q1 * q1) ((q1 + 2) * (q1 + 2)) u w j K
  obtain ⟨-, -, f4⟩ := cr_nat c N (Q * Q) 0 u w j K
  simp only [hu, hw, test_pow10, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»,
    Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», Erlang.erlang.«==/2_integers», c1, c2,
    show (Q : Int) < 10000000000000000000000000000000000 by omega, ite_true, Term.true, Lynx.Except.andAlso_true]
  rcases hc with ⟨rfl, rfl, hEe⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [Nat.pow_zero, Nat.mul_one] at f1 f2 f4
    have q2 : q1 + 2 = 2 * Q + 1 := by omega
    have i1 : ((q1 : Int) * q1 * 10 ^ w ≤ 4 * c * 10 ^ u) := by
      have := f1 (by have := Nat.mul_le_mul (Nat.le_of_lt (by omega : q1 < 2 * Q)) (Nat.le_of_lt (by omega : q1 < 2 * Q)); grind)
      exact_mod_cast this
    have i2 : (4 * (c : Int) * 10 ^ u < ((q1 + 2 : Nat) : Int) * ((q1 + 2 : Nat) : Int) * 10 ^ w) := by
      have := f2 (by rw [q2]; grind)
      exact_mod_cast this
    have i3 : (4 * (Q : Int) * Q * 10 ^ w = 4 * c * 10 ^ u) := by
      have := f4.mpr trivial
      have : (Q * Q * 10 ^ w : Int) = c * 10 ^ u := by exact_mod_cast this
      grind
    simp only [i1, i2, i3, ite_true, floor_div_two, ← hEe, Lynx.Except.ok_bind, Erlang.erlang.«==/2_integers»]
    rfl
  · rw [show 2 * Q - 1 = q1 by omega] at h1
    rw [show 2 * Q + 1 = q1 + 2 by omega] at h2
    have i1 : ((q1 : Int) * q1 * 10 ^ w ≤ 4 * c * 10 ^ u) := by exact_mod_cast f1 h1
    have i2 : (4 * (c : Int) * 10 ^ u < ((q1 + 2 : Nat) : Int) * ((q1 + 2 : Nat) : Int) * 10 ^ w) := by
      exact_mod_cast f2 h2
    have i3 : ¬ (4 * (Q : Int) * Q * 10 ^ w = 4 * c * 10 ^ u) := by
      intro h
      apply h3
      apply f4.mp
      have : (Q * Q * 10 ^ w : Int) = c * 10 ^ u := by grind
      exact_mod_cast this
    have i4 : (1000000000000000000000000000000000 : Int) ≤ Q := by
      have : (10 ^ 33 : Nat) ≤ Q := h4
      simp only [Nat.reducePow] at this
      omega
    simp only [i1, i2, i3, i4, ite_true, ite_false, Term.false, Erlang.erlang.«>=/2_integers»]
    rfl

/-- `exact_flags?/2` accepts no flags when `Q * Q`, scaled, is the operand, and
`:inexact` and `:rounded` otherwise. -/
theorem ef_true (Q : Nat) (E : Int) (c : Nat) (e : Int) (a b j N : Nat) (hx : c * 10 ^ a = N * 10 ^ b)
    (hE : e + b = 2 * (E - j) + a) :
    «exact_flags?/2» (.tuple #[dec 1 Q E, if Q * Q * 100 ^ j = N then .nil else atoms ["inexact", "rounded"]])
      (.tuple #[.integer 1, .integer c, .integer e]) = .ok Term.true := by
  simp only [«exact_flags?/2», dec_keys4, Erlang.erlang.«*/2_integers», min_int, Lynx.Except.ok_bind,
    Erlang.erlang.«-/2_integers»]
  obtain ⟨u, hu⟩ : ∃ u : Nat, e - min e (2 * E) = u := ⟨(e - min e (2 * E)).toNat, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : Nat, 2 * E - min e (2 * E) = w := ⟨(2 * E - min e (2 * E)).toNat, by omega⟩
  have K : c * 10 ^ u * 100 ^ j = N * 10 ^ w := by
    have hp : u + 2 * j + b = w + a := by omega
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < 10) (n := a))
    have h100 : (100 : Nat) ^ j = 10 ^ (2 * j) := by rw [Nat.pow_mul]
    rw [h100]
    calc c * 10 ^ u * 10 ^ (2 * j) * 10 ^ a = c * 10 ^ a * (10 ^ u * 10 ^ (2 * j)) := by grind
      _ = N * 10 ^ b * 10 ^ (u + 2 * j) := by rw [hx, Nat.pow_add]
      _ = N * 10 ^ (w + a) := by rw [Nat.mul_assoc, ← Nat.pow_add, show b + (u + 2 * j) = w + a by omega]
      _ = N * 10 ^ w * 10 ^ a := by rw [Nat.pow_add, Nat.mul_assoc]
  obtain ⟨-, -, f4⟩ := cr_nat c N (Q * Q) 0 u w j K
  simp only [hu, hw, test_pow10, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Erlang.erlang.«==/2_integers»]
  have iff : ((Q : Int) * Q * 10 ^ w = c * 10 ^ u) ↔ Q * Q * 100 ^ j = N := by
    rw [← f4]; constructor <;> intro h <;> exact_mod_cast h
  by_cases ex : Q * Q * 100 ^ j = N
  · simp only [iff.mpr ex, ex, ite_true, Term.true, isMember_true_f, guard_false]
    rfl
  · simp only [(not_congr iff).mpr ex, ex, ite_false, Term.false, isMember_false_t, guard_true]
    rfl

end DecimalLaws
