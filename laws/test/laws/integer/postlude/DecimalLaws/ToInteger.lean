module

public import DecimalLaws.Integral
public import DecimalLaws.Strip
public import Elixir.Decimal.IntegerLawsTest

@[expose] public section

open Lynx

/-!
`Decimal.to_integer/1` on finite decimals whose value is an integer. A zero is
`0`, a nonnegative exponent scales the coefficient up, and a negative exponent
strips the coefficient's trailing zeros (`strip_code`), of which there are at
least as many as the exponent asks for, so the coefficient divides exactly. The
test's `integer_of/1` computes the same value (`integer_of_code`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- A power of ten that divides a coefficient with `k` trailing zeros is at most `10 ^ k`. -/
theorem pow_dvd_le (c' k n : Nat) (h10 : c' % 10 ≠ 0) (d : 10 ^ n ∣ c' * 10 ^ k) : n ≤ k := by
  apply Nat.le_of_not_lt
  intro lt
  have d' : 10 ^ k * 10 ∣ 10 ^ k * c' := by
    rw [Nat.mul_comm (10 ^ k) c', ← Nat.pow_succ]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 10 lt) d
  have := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) d'
  omega

theorem to_integer_integral (s : Int) (c : Nat) (e : Int) (h : Integral c e) :
    «to_integer/1» (dec s c e) =
      .ok (.integer (if 0 ≤ e then s * c * 10 ^ e.toNat else s * ((c : Int) / 10 ^ (-e).toNat))) := by
  rw [«to_integer/1»]
  dl_maps
  by_cases c0 : c = 0
  · subst c0; simp
  split
  · rename_i heq; simp at heq; omega
  rcases Int.lt_trichotomy e 0 with neg | rfl | pos
  · split
    · rename_i heq; simp at heq; omega
    simp only [Erlang.erlang.«is_integer/1», Term.«true», Lynx.Except.ok_bind, Erlang.erlang.«>/2_integers»,
      Erlang.erlang.«</2_integers», show ¬ (0 < e) by omega, neg, ↓reduceIte, strip_code]
    obtain ⟨k, hc, he, h10, hpos⟩ := strip_spec c e (by omega)
    generalize strip c e = r at hc he h10 hpos
    obtain ⟨c', e'⟩ := r
    simp only at hc he h10 hpos
    have hk : (-e).toNat ≤ k := by
      rcases h with h | h | h
      · omega
      · omega
      · rw [hc] at h
        exact pow_dvd_le c' k _ h10 (by exact_mod_cast h)
    simp only [Lynx.Except.andAlso, guard_true, guard_false, Lynx.Except.ok_bind, Erlang.erlang.«>=/2_integers»,
      show 0 ≤ e' by omega, ↓reduceIte, show ¬ 0 ≤ e by omega, Erlang.erlang.«*/2_integers», pow10_int e' (by omega),
      Term.«true», Term.«false»]
    have hp : (10 : Int) ^ k = 10 ^ e'.toNat * 10 ^ (-e).toNat := by rw [← Int.pow_add]; congr 1; omega
    rw [hc, Int.natCast_mul, Int.natCast_pow, show ((10 : Nat) : Int) = 10 from rfl, hp, ← Int.mul_assoc,
      Int.mul_ediv_cancel _ (Int.pow_ne_zero (by decide)), Int.mul_assoc]
  · simp
  · split
    · rename_i heq; simp at heq; omega
    simp only [Erlang.erlang.«is_integer/1», Term.«true», Lynx.Except.ok_bind, Erlang.erlang.«>/2_integers»,
      pos, ↓reduceIte, Erlang.erlang.«*/2_integers», pow10_int e (by omega), show 0 ≤ e by omega,
      Lynx.Except.andAlso, guard_true]

open Elixir.Decimal.IntegerLawsTest in
theorem integer_of_code (s : Int) (c : Nat) (e : Int) :
    «integer_of/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.integer (if 0 ≤ e then s * c * 10 ^ e.toNat else s * ((c : Int) / 10 ^ (-e).toNat))) := by
  rw [«integer_of/1»]
  simp only [Erlang.erlang.«>=/2_integers», guard_ite]
  by_cases e0 : 0 ≤ e
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    simp [test_pow10]
  · obtain ⟨k, hk⟩ : ∃ k : Nat, -e = k := ⟨(-e).toNat, by omega⟩
    simp only [e0, ↓reduceIte, Erlang.erlang.«-/1_integer», Lynx.Except.ok_bind, hk, test_pow10]
    rw [Erlang.erlang.«div/2_nonneg» _ _ (Int.natCast_nonneg c) (Int.pow_ne_zero (by decide))]
    simp

open Elixir.Decimal.IntegerLawsTest in
theorem to_integer_value (x : Term)
    (requires : «to_integer_value:requires/1» x = Except.ok Lynx.Term.true) :
    «to_integer_value:ensures/1» x = Except.ok Lynx.Term.true := by
  simp only [«to_integer_value:requires/1», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨hf, hi⟩ := requires
  obtain ⟨s, c, e, -, rfl⟩ := finite_spec hf
  rw [integral_spec s c e (Int.natCast_nonneg c)] at hi
  have hI : Integral c e := by
    by_cases h : Integral c e
    · exact h
    · simp [h] at hi
  simp only [«to_integer_value:ensures/1», decimal_tuple, Lynx.Except.ok_bind, to_integer_integral s c e hI,
    integer_of_code, Erlang.erlang.«==/2_self»]

end DecimalLaws
