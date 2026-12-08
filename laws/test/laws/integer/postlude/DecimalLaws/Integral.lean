module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.IntegerLawsTest
public import Erlang.program
public import DecimalLaws.Basic
public import DecimalLaws.Finite
public import DecimalLaws.Pow10

@[expose] public section

open Lynx

/-!
`Decimal.integer?/1` on finite decimals. `trailing_zeros_at_least?/2` strips
16 zeros at a time while at least 16 are asked for, and checks the rest with
one remainder; either way it decides whether `10 ^ n` divides the coefficient
(`tzal_spec`), which is what the test's `integral?/1` checks with one
remainder.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem pow_dvd_split (c : Int) (n : Nat) (h : 16 ≤ n) :
    (10 : Int) ^ n ∣ c ↔ (10 : Int) ^ 16 ∣ c ∧ (10 : Int) ^ (n - 16) ∣ c / 10 ^ 16 := by
  have e : (10 : Int) ^ n = 10 ^ 16 * 10 ^ (n - 16) := by
    rw [← Int.pow_add]; congr 1; omega
  constructor
  · intro d
    have d16 : (10 : Int) ^ 16 ∣ c := Int.dvd_trans ⟨10 ^ (n - 16), e⟩ d
    refine ⟨d16, ?_⟩
    obtain ⟨q, rfl⟩ := d16
    rw [Int.mul_ediv_cancel_left _ (by decide)]
    rw [e] at d
    exact (Int.mul_dvd_mul_iff_left (by decide)).mp d
  · rintro ⟨⟨q, rfl⟩, d⟩
    rw [Int.mul_ediv_cancel_left _ (by decide)] at d
    rw [e]
    exact Int.mul_dvd_mul_left _ d

theorem tzal_spec (c : Int) (hc : 0 ≤ c) (n : Nat) :
    «trailing_zeros_at_least?/2» (.integer c) (.integer n) =
      .ok (if (10 : Int) ^ n ∣ c then Term.true else Term.false) := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    rw [«trailing_zeros_at_least?/2».eq_def]
    by_cases n0 : n = 0
    · subst n0; simp
    split
    · rename_i heq; simp at heq; omega
    simp only [Erlang.erlang.«>=/2_integers», guard_ite]
    by_cases big : (16 : Int) ≤ n
    · simp only [big, ↓reduceIte]
      rw [Erlang.erlang.«rem/2_nonneg» _ _ hc (by decide)]
      simp only [Lynx.Except.ok_bind]
      simp only [pow_dvd_split c n (by omega)]
      split
      · rename_i heq
        simp only [Term.integer.injEq] at heq
        rw [Erlang.erlang.«div/2_nonneg» _ _ hc (by decide)]
        have e : (n : Int) - 16 = ((n - 16 : Nat) : Int) := by omega
        simp only [Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», e]
        rw [ih (n - 16) (by omega) (c / 10000000000000000) (Int.ediv_nonneg hc (by decide))]
        have d : (10000000000000000 : Int) ∣ c := Int.dvd_of_emod_eq_zero heq
        simp [d]
      · rename_i hne
        have d : ¬ (10000000000000000 : Int) ∣ c := by
          intro d
          exact hne (by rw [Int.emod_eq_zero_of_dvd d])
        simp [d]
    · simp only [big, ↓reduceIte, pow10_nat, Lynx.Except.ok_bind]
      rw [Erlang.erlang.«rem/2_nonneg» _ _ hc (Int.pow_ne_zero (by decide))]
      simp only [Lynx.Except.ok_bind, Erlang.erlang.«==/2_integers», Int.dvd_iff_emod_eq_zero]

/-- What the test's `integral?/1` decides. -/
abbrev Integral (c e : Int) : Prop := c = 0 ∨ 0 ≤ e ∨ (10 : Int) ^ (-e).toNat ∣ c

theorem integer_q_spec (n : Nat) (s c e : Int) (hc : 0 ≤ c) :
    «integer?/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s c e) =
      .ok (if Integral c e then Term.true else Term.false) := by
  rw [ofTable_succ, «integer?/1».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  by_cases c0 : c = 0
  · subst c0; simp [Integral]
  split
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq; omega
  simp only [Erlang.erlang.«>=/2_integers», guard_ite]
  by_cases e0 : 0 ≤ e
  · simp [e0, Integral]
  obtain ⟨k, hk⟩ : ∃ k : Nat, -e = k := ⟨(-e).toNat, by omega⟩
  simp only [e0, ↓reduceIte, Erlang.erlang.«-/1_integer», Lynx.Except.ok_bind, hk, tzal_spec c hc]
  simp [Integral, c0, e0, hk]

open Elixir.Decimal.IntegerLawsTest in
theorem integral_spec (s c e : Int) (hc : 0 ≤ c) :
    «integral?/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (if Integral c e then Term.true else Term.false) := by
  rw [«integral?/1»]
  simp only [Erlang.erlang.«==/2_integers», Erlang.erlang.«>=/2_integers»]
  by_cases c0 : c = 0
  · simp [c0, Integral]
  by_cases e0 : 0 ≤ e
  · simp [c0, e0, Integral]
  simp only [c0, e0, ↓reduceIte, Lynx.Except.orElse_false, Term.«false», Erlang.erlang.«-/1_integer»,
    Lynx.Except.ok_bind]
  obtain ⟨k, hk⟩ : ∃ k : Nat, -e = k := ⟨(-e).toNat, by omega⟩
  simp only [hk, test_pow10, Lynx.Except.ok_bind]
  rw [Erlang.erlang.«rem/2_nonneg» _ _ hc (Int.pow_ne_zero (by decide))]
  simp [Integral, c0, e0, hk, Int.dvd_iff_emod_eq_zero]

open Elixir.Decimal.IntegerLawsTest in
theorem integer_value (x : Term)
    (requires : «integer_value:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «integer_value:ensures/1» Erlang.program.fun_table depth x = Except.ok Lynx.Term.true := by
  obtain ⟨s, c, e, -, rfl⟩ := finite_spec requires
  have hc : (0 : Int) ≤ c := Int.natCast_nonneg c
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «integer_value:ensures/1», decimal_tuple, Lynx.Except.ok_bind, integer_q_spec n s c e hc,
    integral_spec s c e hc, Erlang.erlang.«==/2_self»]

end DecimalLaws
