module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Basic

@[expose] public section

set_option linter.unusedSimpArgs false

open Lynx

/-!
`Decimal.integer_division/6` on coefficients below `10 ^ 34` with exponent zero
in the default precision. Its quotient is the truncated quotient of the
coefficients: `div_adjust/4` multiplies both by the same power of ten, which
`Int.ediv` cancels, and the digit counts never reject a quotient this small.
A zero quotient comes back as `:zero` or as a zero coefficient.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem nd_mono {a b : Nat} (h : a ≤ b) : nd a ≤ nd b := by
  obtain ⟨a1, a2, a3⟩ := nd_int a
  obtain ⟨b1, b2, b3⟩ := nd_int b
  by_cases c : nd a ≤ nd b
  · exact c
  · rcases a3 with a3 | a3
    · omega
    · have := ipow_le (show nd b ≤ nd a - 1 by omega)
      omega

theorem div_adjust_spec (c1 c2 : Int) (l1 l2 : Nat) (hl : l2 ≤ l1) :
    «div_adjust/4» (.integer c1) (.integer l1) (.integer c2) (.integer l2) =
      .ok (if c1 < c2 * 10 ^ (l1 - l2) then
        .tuple #[.integer (c1 * 10), .integer (c2 * 10 ^ (l1 - l2)), .integer ((l2 : Int) - l1 + 1)]
      else .tuple #[.integer c1, .integer (c2 * 10 ^ (l1 - l2)), .integer ((l2 : Int) - l1)]) := by
  rw [«div_adjust/4»]
  simp only [Erlang.erlang.«-/2_integers», Erlang.erlang.«>=/2_integers», Lynx.Except.ok_bind]
  by_cases e : l1 = l2
  · subst e
    have z : ((l1 : Int) - l1) = ((0 : Nat) : Int) := by omega
    simp only [Int.sub_self, Int.le_refl, ↓reduceIte, Term.«true», Nat.sub_self, Int.pow_zero, Int.mul_one]
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, pow10_spec]
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Int.pow_zero, Int.mul_one,
      Lynx.Except.pure_eq_ok, Erlang.erlang.«</2_integers», Erlang.erlang.«+/2_integers»]
    by_cases lt : c1 < c2 <;> simp [lt]
  · have n : ¬ (0 : Int) ≤ (l2 : Int) - l1 := by omega
    have g : -((l2 : Int) - l1) = ((l1 - l2 : Nat) : Int) := by omega
    simp only [n, ↓reduceIte, Term.«false», Erlang.erlang.«-/1_integer», g, pow10_spec, Lynx.Except.ok_bind,
      Erlang.erlang.«*/2_integers», Lynx.Except.pure_eq_ok, Erlang.erlang.«</2_integers»,
      Erlang.erlang.«+/2_integers»]
    by_cases lt : c1 < c2 * 10 ^ (l1 - l2) <;> simp [lt]

theorem and_true_ite (p : Prop) [Decidable p] :
    Erlang.erlang.«and/2» Term.true (if p then Term.true else Term.false) =
      .ok (if p then Term.true else Term.false) := by
  by_cases h : p <;> simp [h, Erlang.erlang.«and/2»]

theorem strict_true_ite (p : Prop) [Decidable p] :
    Erlang.erlang.«=:=/2» (if p then Term.true else Term.false) (.atom "true") =
      .ok (if p then Term.true else Term.false) := by
  by_cases h : p <;> simp [h, Erlang.erlang.«=:=/2»]

theorem andAlso_ite2 (p q : Prop) [Decidable p] [Decidable q] (b : Bool) :
    Lynx.Except.andAlso (.ok (if p then Term.true else Term.false)) (.ok (if q then Term.true else Term.false)) b =
      .ok (if p ∧ q then Term.true else Term.false) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h']

theorem and_tt : Erlang.erlang.«and/2» (.atom "true") (.atom "true") = .ok (.atom "true") := by
  simp [Erlang.erlang.«and/2»]

theorem and_tf : Erlang.erlang.«and/2» (.atom "true") (.atom "false") = .ok (.atom "false") := by
  simp [Erlang.erlang.«and/2»]

theorem pow10_eq (k : Int) (n : Nat) (h : k = n) : «pow10/1» (.integer k) = .ok (.integer (10 ^ n)) := by
  subst h; exact pow10_spec n

theorem scale_ediv (a b : Int) (g : Nat) : (a * 10 ^ g) / (b * 10 ^ g) = a / b :=
  Int.mul_ediv_mul_of_pos_left _ _ (Int.pow_pos (by decide))

theorem intdiv_spec (s : Int) (c1 c2 : Nat) (h2 : 0 < c2) (h1 : (c1 : Int) < 10 ^ 34)
    (h2' : (c2 : Int) < 10 ^ 34) :
    «integer_division/6» (.integer s) (.integer c1) (.integer 0) (.integer c2) (.integer 0) (.integer 34) =
      .ok (if c1 < c2 then .atom "zero" else .tuple #[.atom "ok", dec s ((c1 : Int) / c2) 0]) := by
  rw [«integer_division/6».eq_def]
  by_cases z : c1 = 0
  · subst z
    simp [show 0 < c2 from h2]
  split
  · rename_i heq; simp at heq; omega
  simp only [Erlang.erlang.«=:=/2_self», Erlang.erlang.«</2_integers», Lynx.Except.ok_bind, and_true_ite,
    guard_ite]
  by_cases lt : (c1 : Int) < c2
  · simp [lt, show c1 < c2 by omega]
  simp only [lt, ↓reduceIte, show ¬ c1 < c2 by omega, andAlso_ite2, strict_true_ite,
    Lynx.Except.tryWith_ok, Lynx.Except.ok_bind, and_true_ite, guard_ite]
  have q1 : 1 ≤ (c1 : Int) / c2 := (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  have q2 : (c1 : Int) / c2 ≤ c1 := Int.ediv_le_self _ (by omega)
  by_cases small : (c1 : Int) < 1000000000 ∧ (c2 : Int) < 1000000000
  · simp only [small, and_self, ↓reduceIte, Term.«true», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
    rw [and_tt, guard_tt]
    rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by omega)]
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«==/2_integers», show ¬ (c1 : Int) / c2 = 0 by omega,
      ↓reduceIte, Term.«false», Int.reduceLT, Lynx.Except.andAlso_false, Lynx.Except.pure_eq_ok]
  simp only [small, ↓reduceIte, Term.«true», Term.«false», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
    and_tf, guard_ff]
  simp only [coef_length_spec, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»,
    Erlang.erlang.«-/2_integers», Erlang.erlang.«</2_integers», Erlang.erlang.«>/2_integers»]
  have m := nd_mono (show c2 ≤ c1 by omega)
  have l1 := nd_le_34 c1 h1
  have := (nd_int c2).1
  simp (disch := omega) only [ite_f, Term.«false»]
  rw [div_adjust_spec _ _ _ _ m]
  have hp : (0 : Int) < 10 ^ (nd c1 - nd c2) := Int.pow_pos (by decide)
  by_cases A : (c1 : Int) < c2 * 10 ^ (nd c1 - nd c2)
  · have g1 : 1 ≤ nd c1 - nd c2 := by
      by_cases g : nd c1 - nd c2 = 0
      · rw [g] at A; simp at A; omega
      · omega
    simp only [A, ↓reduceIte, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», Erlang.erlang.«+/2_integers»,
      Erlang.erlang.«=</2_integers», Erlang.erlang.«>/2_integers»]
    simp (disch := omega) only [ite_f, Term.«false»]
    rw [pow10_eq _ (nd c1 - nd c2 - 1) (by omega)]
    have e : (c1 : Int) * 10 * 10 ^ (nd c1 - nd c2 - 1) = c1 * 10 ^ (nd c1 - nd c2) := by
      rw [Int.mul_assoc, ← Int.pow_succ', show nd c1 - nd c2 - 1 + 1 = nd c1 - nd c2 by omega]
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», e]
    rw [Erlang.erlang.«div/2_nonneg» _ _ (Int.mul_nonneg (by omega) (Int.le_of_lt hp))
      (Int.ne_of_gt (Int.mul_pos (by omega) hp)), scale_ediv, pow10_eq 34 34 rfl]
    simp (disch := omega) only [Lynx.Except.ok_bind, Erlang.erlang.«>/2_integers», ite_f, Term.«false»]
  · simp only [A, ↓reduceIte, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», Erlang.erlang.«+/2_integers»,
      Erlang.erlang.«=</2_integers», Erlang.erlang.«>/2_integers»]
    simp (disch := omega) only [ite_f, Term.«false»]
    rw [pow10_eq _ (nd c1 - nd c2) (by omega)]
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers»]
    rw [Erlang.erlang.«div/2_nonneg» _ _ (Int.mul_nonneg (by omega) (Int.le_of_lt hp))
      (Int.ne_of_gt (Int.mul_pos (by omega) hp)), scale_ediv, pow10_eq 34 34 rfl]
    simp (disch := omega) only [Lynx.Except.ok_bind, Erlang.erlang.«>/2_integers», ite_f, Term.«false»]

end DecimalLaws
