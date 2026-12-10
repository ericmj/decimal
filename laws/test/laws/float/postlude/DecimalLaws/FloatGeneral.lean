module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.Digits
public import DecimalLaws.FloatBase
public import DecimalLaws.FloatCheck
public import DecimalLaws.FloatBits
public import DecimalLaws.FloatBuild

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)

/-!
The general path of `Decimal.to_float/1`: a nonzero decimal within the bounds
passes `check_dbl_min_max/1` (`check_code`), `ratio/2` writes its value as
`c * 10 ^ e.toNat / 10 ^ (-e).toNat` (`gn_ratio`), `scale_down/3` or
`scale_up/3` brings the quotient to 53 bits (`scale_down_code`,
`scale_up_code`), and `decimal_to_float/4` rounds it to the float `Mid` accepts
(`build_code`). The bounds keep the binary exponent within the normal range
(`gn_bounds`).
-/

namespace DecimalLaws

set_option exponentiation.threshold 1100

theorem gn_ratio (c : Nat) (e : Int) :
    Elixir.Decimal.«ratio/2» (.integer c) (.integer e) =
      .ok (.tuple #[.integer (c * 10 ^ e.toNat : Nat), .integer (10 ^ (-e).toNat : Nat)]) := by
  unfold Elixir.Decimal.«ratio/2»
  by_cases e0 : 0 ≤ e
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    simp only [ge_int, tb_of_pos e0, pow10_nat, Lynx.Except.ok_bind, mul_int,
      Lynx.Except.pure_eq_ok, Int.toNat_natCast]
    rw [show (-(k : Int)).toNat = 0 by omega]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
    simp only [ge_int, guard_tb, e0, ite_false, lt_int, show -(k : Int) < 0 by omega, ite_true,
      neg_int, Int.neg_neg, pow10_nat, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]
    rw [show (-(k : Int)).toNat = 0 by omega]
    simp

/-- The bounds of `check_code` on the numerator and denominator `ratio/2` builds. -/
theorem gn_bounds (c : Nat) (e : Int)
    (lo : 22250738585072014 * 10 ^ (-324 - e).toNat ≤ c * 10 ^ (e + 324).toNat)
    (hi : c * 10 ^ (e - 292).toNat ≤ 17976931348623158 * 10 ^ (292 - e).toNat) :
    22250738585072014 * 10 ^ (-e).toNat ≤ c * 10 ^ e.toNat * 10 ^ 324 ∧
      c * 10 ^ e.toNat ≤ 17976931348623158 * 10 ^ 292 * 10 ^ (-e).toNat := by
  constructor
  · have i1 : (e + 324).toNat + (-e).toNat = e.toNat + 324 + (-324 - e).toNat := by omega
    have h1 := Nat.mul_le_mul_right (10 ^ (-e).toNat) lo
    have e1 : c * 10 ^ (e + 324).toNat * 10 ^ (-e).toNat =
        (c * 10 ^ e.toNat * 10 ^ 324) * 10 ^ (-324 - e).toNat := by
      rw [Nat.mul_assoc, ← Nat.pow_add, i1, Nat.pow_add, Nat.pow_add]; ac_rfl
    have e2 : 22250738585072014 * 10 ^ (-324 - e).toNat * 10 ^ (-e).toNat =
        (22250738585072014 * 10 ^ (-e).toNat) * 10 ^ (-324 - e).toNat := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (10 ^ (-324 - e).toNat)]
    rw [e1, e2] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide))
  · have i2 : (e - 292).toNat + (292 + (-e).toNat) = e.toNat + (292 - e).toNat := by omega
    have h2 := Nat.mul_le_mul_right (10 ^ (292 + (-e).toNat)) hi
    have e3 : c * 10 ^ (e - 292).toNat * 10 ^ (292 + (-e).toNat) =
        (c * 10 ^ e.toNat) * 10 ^ (292 - e).toNat := by
      rw [Nat.mul_assoc, ← Nat.pow_add, i2, Nat.pow_add, Nat.mul_assoc]
    have e4 : 17976931348623158 * 10 ^ (292 - e).toNat * 10 ^ (292 + (-e).toNat) =
        (17976931348623158 * 10 ^ 292 * 10 ^ (-e).toNat) * 10 ^ (292 - e).toNat := by
      rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (10 ^ (292 - e).toNat),
        Nat.mul_assoc]
    rw [e3, e4] at h2
    exact Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos (by decide))

/-- Below DBL_MAX, `scale_down/3` leaves a binary exponent of at most 1023, and the
quotient at exponent 1023 stays below the midpoint to `2 ^ 1024`. -/
theorem gn_down (D0 N0 k : Nat) (hD : 1 ≤ D0) (h1 : D0 * 2 ^ k * 2 ^ 52 ≤ N0)
    (hi : N0 ≤ 17976931348623158 * 10 ^ 292 * D0) :
    k ≤ 971 ∧ (k = 971 → 2 * N0 < (2 ^ 54 - 1) * (D0 * 2 ^ k)) := by
  have h3 : 2 ^ k * 2 ^ 52 * D0 ≤ 17976931348623158 * 10 ^ 292 * D0 := by
    rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ k)]; exact Nat.le_trans h1 hi
  have h4 := Nat.le_of_mul_le_mul_right h3 (by omega)
  constructor
  · apply Nat.not_lt.mp
    intro big
    have := Nat.mul_le_mul_right (2 ^ 52) (Nat.pow_le_pow_right (n := 2) (by decide) (show 972 ≤ k by omega))
    have := Nat.le_trans this h4
    exact absurd this (by decide +kernel)
  · rintro rfl
    have m : 2 * (17976931348623158 * 10 ^ 292) < (2 ^ 54 - 1) * 2 ^ 971 := by decide +kernel
    have := Nat.mul_lt_mul_of_pos_right m (show 0 < D0 by omega)
    have : 2 * N0 ≤ 2 * (17976931348623158 * 10 ^ 292) * D0 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hi
    rw [Nat.mul_comm D0, ← Nat.mul_assoc]
    omega

/-- Above DBL_MIN, `scale_up/3` shifts by at most 1074 bits. -/
theorem gn_up (D0 N0 k : Nat) (h2 : N0 * 2 ^ k < 2 * (D0 * 2 ^ 52))
    (lo : 22250738585072014 * D0 ≤ N0 * 10 ^ 324) : k ≤ 1074 := by
  apply Nat.not_lt.mp
  intro big
  have a := Nat.mul_le_mul_right (2 ^ k) lo
  have b : N0 * 10 ^ 324 * 2 ^ k < 2 * (D0 * 2 ^ 52) * 10 ^ 324 := by
    rw [Nat.mul_right_comm]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
  have c : 22250738585072014 * 2 ^ k * D0 < 2 ^ 53 * 10 ^ 324 * D0 := by
    have : 2 * (D0 * 2 ^ 52) * 10 ^ 324 = 2 ^ 53 * 10 ^ 324 * D0 := by
      rw [Nat.mul_comm D0, ← Nat.mul_assoc, Nat.mul_right_comm]
    rw [Nat.mul_right_comm]; omega
  have d := Nat.lt_of_mul_lt_mul_right c
  have := Nat.mul_le_mul_left 22250738585072014 (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1075 ≤ k by omega))
  have : ¬ (22250738585072014 * 2 ^ 1075 < 2 ^ 53 * 10 ^ 324) := by decide +kernel
  omega

theorem gn_dval (c : Nat) (e : Int) :
    dval c e = ((c * 10 ^ e.toNat : Nat) : Rat) / ((10 ^ (-e).toNat : Nat) : Rat) := by
  unfold dval
  by_cases e0 : 0 ≤ e
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    rw [show (-(k : Int)).toNat = 0 by omega, Int.toNat_natCast, Rat.zpow_natCast]
    simp only [Rat.natCast_mul, Rat.natCast_pow, Nat.pow_zero, Rat.div_def]
    grind
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
    rw [show (-(k : Int)).toNat = 0 by omega, show (-(-(k : Int))).toNat = k by omega, Rat.zpow_neg,
      Rat.zpow_natCast]
    simp [Rat.natCast_pow, Rat.div_def]

theorem gn_down_val (N0 D0 k : Nat) (hD : 1 ≤ D0) :
    (N0 : Rat) / ((D0 * 2 ^ k : Nat) : Rat) * (2 : Rat) ^ (((52 + k : Nat) : Int) - 52) =
      (N0 : Rat) / (D0 : Rat) := by
  rw [show ((52 + k : Nat) : Int) - 52 = (k : Int) by omega, Rat.zpow_natCast, Rat.natCast_mul,
    Rat.natCast_pow]
  have : (2 : Rat) ^ k ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have : (D0 : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hD)
  have two : ((2 : Nat) : Rat) = 2 := rfl
  rw [two]
  grind

theorem gn_up_val (N0 D0 k : Nat) :
    ((N0 * 2 ^ k : Nat) : Rat) / (D0 : Rat) * (2 : Rat) ^ (((52 : Int) - (k : Int)) - 52) =
      (N0 : Rat) / (D0 : Rat) := by
  rw [show ((52 : Int) - (k : Int)) - 52 = -(k : Int) by omega, Rat.zpow_neg, Rat.zpow_natCast,
    Rat.natCast_mul, Rat.natCast_pow]
  have : (2 : Rat) ^ k ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have two : ((2 : Nat) : Rat) = 2 := rfl
  rw [two]
  grind

theorem general_code (D D' : Dispatcher) (hD : D.inner = some D') (s : Int) (hs : s = 1 ∨ s = -1)
    (c : Nat) (e : Int) (c1 : 1 ≤ c) (slow : ¬ (c ≤ 2 ^ 53 ∧ -22 ≤ e ∧ e ≤ 22))
    (lo : 22250738585072014 * 10 ^ (-324 - e).toNat ≤ c * 10 ^ (e + 324).toNat)
    (hi : c * 10 ^ (e - 292).toNat ≤ 17976931348623158 * 10 ^ (292 - e).toNat) :
    ∃ v : FiniteFloat, Elixir.Decimal.«to_float/1» D (dec s c e) = .ok (.float v) ∧
      v.negative = decide (s = -1) ∧ Mid (dval c e) v := by
  rw [Elixir.Decimal.«to_float/1».eq_def]
  dl_maps
  split
  · rename_i h _; simp at h; omega
  · rename_i h _; simp at h; omega
  simp only [Erlang.erlang.«is_integer/1».eq_1, gt_int, le_int, ge_int,
    tb_of_pos (show (0 : Int) < c by omega), Term.true, Result.ofExcept_ok, rand_true]
  have g : ((Result.ok (tb ((c : Int) ≤ 9007199254740992))).andAlso
      ((Result.ok (tb (-22 ≤ e))).andAlso (Result.ok (tb (e ≤ 22))))) = Result.ok (.atom "false") := by
    by_cases h1 : (c : Int) ≤ 9007199254740992 <;> by_cases h2 : -22 ≤ e <;> by_cases h3 : e ≤ 22 <;>
      simp only [tb_of_pos, tb_of_neg, h1, h2, h3, not_false_eq_true, rand_true, rand_false] <;> omega
  rw [g, rguard_false, check_code D D' hD s hs c e c1 lo hi, rok_bind]
  dl_maps
  rw [gn_ratio, Result.ofExcept_ok, rok_bind]
  obtain ⟨blo, bhi⟩ := gn_bounds c e lo hi
  have val := gn_dval c e
  generalize c * 10 ^ e.toNat = N0 at blo bhi val ⊢
  generalize hd : 10 ^ (-e).toNat = D0 at blo bhi val ⊢
  have hD0 : 1 ≤ D0 := by rw [← hd]; exact Nat.pow_pos (by decide)
  have hN0 : 1 ≤ N0 := by
    apply Nat.pos_of_ne_zero; intro z; subst z
    rw [Nat.zero_mul] at blo; omega
  have b52 : ∀ a : Int, Erlang.erlang.«bsl/2» (.integer a) (.integer 52) = .ok (.integer (a * 2 ^ 52)) :=
    fun a => bl_bsl a 52
  have cast : (D0 : Int) * 2 ^ 52 = ((D0 * 2 ^ 52 : Nat) : Int) := by rw [Int.natCast_mul, Int.natCast_pow]; rfl
  simp only [b52, Result.ofExcept_ok, rok_bind, eq_int, tb_of_neg (show ¬ (N0 : Int) = 0 by omega), ge_int,
    cast]
  by_cases hb : D0 * 2 ^ 52 ≤ N0
  · obtain ⟨k, hk, k1, k2⟩ := scale_down_code D0 N0 hD0 hb
    obtain ⟨kle, top⟩ := gn_down D0 N0 k hD0 k1 bhi
    obtain ⟨v, hv, sign, mid⟩ := build_code s hs N0 (D0 * 2 ^ k) ((52 + k : Nat) : Int)
      (Nat.mul_pos hD0 (Nat.pow_pos (by decide))) k1 k2 (by omega) (by omega)
      (fun h => top (by omega))
    refine ⟨v, ?_, sign, ?_⟩
    · simp only [tb_of_pos (show ((D0 * 2 ^ 52 : Nat) : Int) ≤ N0 by exact_mod_cast hb), hk,
        Result.ofExcept_ok, rok_bind, hv]
    · rw [gn_down_val N0 D0 k hD0, ← val] at mid; exact mid
  · have hlt : N0 < D0 * 2 ^ 52 := by omega
    obtain ⟨k, hk, k1, k2⟩ := scale_up_code N0 (D0 * 2 ^ 52) hN0 hlt
    have kle := gn_up D0 N0 k k2 blo
    have e53 : D0 * 2 ^ 53 = 2 * (D0 * 2 ^ 52) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    obtain ⟨v, hv, sign, mid⟩ := build_code s hs (N0 * 2 ^ k) D0 ((52 : Int) - (k : Int)) hD0
      k1 (e53 ▸ k2)
      (by omega) (by omega) (fun h => by omega)
    refine ⟨v, ?_, sign, ?_⟩
    · simp only [tb_of_neg (show ¬ ((D0 * 2 ^ 52 : Nat) : Int) ≤ N0 by exact_mod_cast hb), hk,
        Result.ofExcept_ok, rok_bind, hv]
    · rw [gn_up_val N0 D0 k, ← val] at mid; exact mid

end DecimalLaws
