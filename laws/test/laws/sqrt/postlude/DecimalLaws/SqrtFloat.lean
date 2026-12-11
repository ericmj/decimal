module

public import Lynx
public import Elixir.Decimal

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)

/-!
The float seed of `Decimal.sqrt/1`. From the estimate `:math.sqrt/1` returns,
scaled by `float_pow10/1` (`seedA_spec`) or taken of the scaled operand
(`seedB_spec`), and widened by `1.000000000001`, the seed squares to at least
the scaled operand: four relative errors of at most `2 ^ -53` stay below the
margin. A seed at or above the square root truncates to at least the integer
square root (`trunc_seed`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem fl_mag_nonneg (v : FiniteFloat) : 0 ≤ v.magnitude := by
  unfold FiniteFloat.magnitude
  split
  · split
    · exact Rat.le_refl
    · exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.zpow_nonneg (by decide))
  · exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.zpow_nonneg (by decide))

theorem fl_toRat (v : FiniteFloat) (h : v.negative = false) : v.toRat = v.magnitude := by
  simp [FiniteFloat.toRat, h]

theorem fl_neg_of_pos (v : FiniteFloat) (h : 0 < v.toRat) : v.negative = false := by
  cases hv : v.negative
  · rfl
  · have := fl_mag_nonneg v
    simp only [FiniteFloat.toRat, hv, ite_true] at h
    grind

theorem rat_two_pow (n : Nat) : (2 : Rat) ^ n = ((2 ^ n : Nat) : Rat) := by
  rw [Rat.natCast_pow]; rfl

theorem rat_ten_pow (n : Nat) : (10 : Rat) ^ n = ((10 ^ n : Nat) : Rat) := by
  rw [Rat.natCast_pow]; rfl

theorem rat_d53 : (2 : Rat) ^ 53 - 1 = ((2 ^ 53 - 1 : Nat) : Rat) := by
  have h0 : (2 ^ 53 - 1 : Nat) + 1 = 2 ^ 53 := by decide
  have h1 := congrArg (fun n : Nat => (n : Rat)) h0
  simp only [Rat.natCast_add, ← rat_two_pow] at h1
  have : ((1 : Nat) : Rat) = 1 := rfl
  grind

theorem rat_106 : (2 : Rat) ^ 106 = 2 ^ 53 * 2 ^ 53 := by
  rw [rat_two_pow, rat_two_pow, ← Rat.natCast_mul]

theorem rat_e53 : (2 : Rat) ^ 53 = 9007199254740992 := by rfl

theorem rat_cast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr h

theorem rat_cast_nonneg (a : Nat) : 0 ≤ (a : Rat) := Rat.natCast_nonneg

/-- A float from exponent 1075 up is an integer. -/
theorem fl_mag_big (v : FiniteFloat) (h : 1075 ≤ v.exponent.val) :
    v.magnitude = (((2 ^ 52 + v.fraction.val) * 2 ^ (v.exponent.val - 1075) : Nat) : Rat) := by
  unfold FiniteFloat.magnitude
  rw [ite_eq_right_of_eq_false _ _ (by simp; omega)]
  rw [show Int.ofNat v.exponent.val - 1075 = ((v.exponent.val - 1075 : Nat) : Int) by
    simp only [Int.ofNat_eq_natCast]; omega, Rat.zpow_natCast, rat_two_pow, ← Rat.natCast_mul]

/-- A float of exponent 1023 is one plus its fraction over `2 ^ 52`. -/
theorem fl_mag_1023 (v : FiniteFloat) (h : v.exponent.val = 1023) :
    v.magnitude * 4503599627370496 = 4503599627370496 + (v.fraction.val : Rat) := by
  have e : (4503599627370496 : Rat) = 2 ^ 52 := by rfl
  unfold FiniteFloat.magnitude
  rw [ite_eq_right_of_eq_false _ _ (by simp; omega), h, show Int.ofNat 1023 - 1075 = -((52 : Nat) : Int) from rfl,
    Rat.zpow_neg, Rat.zpow_natCast, Rat.mul_assoc, e, Rat.inv_mul_cancel _ (by decide), Rat.mul_one,
    Rat.natCast_add, rat_two_pow]

theorem fl_tiny : (2 : Rat) ^ (-1022 : Int) ≤ 1 / 4 := by
  rw [show (-1022 : Int) = -((1022 : Nat) : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast]
  have h := Rat.inv_mul_cancel ((2 : Rat) ^ 1022) (by grind)
  have h2 : 0 ≤ ((2 : Rat) ^ 1022)⁻¹ := by grind
  grind

theorem fl_mul (x y p : FiniteFloat) (h : x.mul y = some p) :
    Erlang.erlang.«*/2» (.float x) (.float y) = .ok (.float p) := by
  have e : Erlang.erlang.«*/2» (.float x) (.float y) =
      (x.mul y).elim (throw (.error (.atom "badarith"))) fun value => .ok (.float value) := rfl
  rw [e, h]
  rfl

theorem fl_mul_int (n : Int) (x c p : FiniteFloat) (hc : FiniteFloat.ofInt n = some c)
    (h : c.mul x = some p) : Erlang.erlang.«*/2» (.integer n) (.float x) = .ok (.float p) := by
  have e : Erlang.erlang.«*/2» (.integer n) (.float x) =
      (FiniteFloat.ofInt n >>= (·.mul x)).elim (throw (.error (.atom "badarith")))
        fun value => .ok (.float value) := rfl
  rw [e, hc, Option.bind_eq_bind, Option.bind_some, h]
  rfl

theorem fl_sqrt (x r : FiniteFloat) (h : x.sqrt = some r) :
    Erlang.math.«sqrt/1» (.float x) = .ok (.float r) := by
  rw [Erlang.math.sqrt_float, h]

theorem fl_some {o : Option FiniteFloat} (h : o.isSome) : ∃ v, o = some v := by
  cases o with
  | none => simp at h
  | some v => exact ⟨v, rfl⟩

set_option exponentiation.threshold 1024 in
/-- A product of floats from `1 / 4` up to `2 ^ 1000` in magnitude, within its
relative error. -/
theorem fl_mul_spec (x y : FiniteFloat) (hx : x.negative = false) (hy : y.negative = false)
    (lo : 1 / 4 ≤ x.magnitude * y.magnitude) (hi : x.magnitude * y.magnitude ≤ ((2 ^ 1000 : Nat) : Rat)) :
    ∃ p : FiniteFloat, x.mul y = some p ∧ p.negative = false ∧
      (2 ^ 53 - 1) * (x.magnitude * y.magnitude) ≤ 2 ^ 53 * p.magnitude ∧
      2 ^ 53 * p.magnitude ≤ (2 ^ 53 + 1) * (x.magnitude * y.magnitude) := by
  have bound : ((2 ^ 1000 : Nat) : Rat) < 2 ^ 1024 - 2 ^ 970 := by decide +kernel
  obtain ⟨p, hp⟩ := fl_some (FiniteFloat.mul_isSome_of_lt x y (Std.lt_of_le_of_lt hi bound))
  have tiny := fl_tiny
  obtain ⟨b1, b2, hn⟩ := FiniteFloat.mul_bounds hp (by grind)
  refine ⟨p, hp, by rw [hn, hx, hy]; rfl, b1, b2⟩

theorem rat_le_of_sq (a b : Rat) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  apply Rat.not_lt.mp
  intro hc
  have h1 : b * b ≤ b * a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hc) hb
  have h2 : b * a < a * a := Rat.mul_lt_mul_of_pos_right hc (Std.lt_of_le_of_lt hb hc)
  grind

theorem rat_mul_le (a b c d : Rat) (h1 : a ≤ b) (h2 : c ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * c ≤ b * d := by
  have := Rat.mul_le_mul_of_nonneg_right h1 hc
  have := Rat.mul_le_mul_of_nonneg_left h2 hb
  grind

theorem rat_sq_le (a b : Rat) (h : a ≤ b) (ha : 0 ≤ a) : a * a ≤ b * b :=
  rat_mul_le a b a b h h (Std.le_trans ha h) ha

/-- The margin covers the relative errors of four and of five roundings. -/
theorem fl_margin (m : Rat) (h : m * 4503599627370496 = 4503599627370496 + 4504) :
    ((2 : Rat) ^ 53) ^ 8 ≤ (2 ^ 53 - 1) ^ 8 * (m * m) ∧ ((2 : Rat) ^ 53) ^ 5 ≤ (2 ^ 53 - 1) ^ 5 * (m * m) := by
  have e52 : (4503599627370496 : Rat) = ((2 ^ 52 : Nat) : Rat) := by rfl
  have e4504 : (4504 : Rat) = ((4504 : Nat) : Rat) := by rfl
  have r8 : ((2 : Rat) ^ 53) ^ 8 * (4503599627370496 * 4503599627370496) ≤
      (2 ^ 53 - 1) ^ 8 * ((4503599627370496 + 4504) * (4503599627370496 + 4504)) := by
    rw [rat_d53, rat_two_pow 53, e52, e4504]
    simp only [← Rat.natCast_pow, ← Rat.natCast_mul, ← Rat.natCast_add, Rat.natCast_le_natCast]
    decide
  have r5 : ((2 : Rat) ^ 53) ^ 5 * (4503599627370496 * 4503599627370496) ≤
      (2 ^ 53 - 1) ^ 5 * ((4503599627370496 + 4504) * (4503599627370496 + 4504)) := by
    rw [rat_d53, rat_two_pow 53, e52, e4504]
    simp only [← Rat.natCast_pow, ← Rat.natCast_mul, ← Rat.natCast_add, Rat.natCast_le_natCast]
    decide
  rw [← h] at r8 r5
  have p : (0 : Rat) < 4503599627370496 * 4503599627370496 := by grind
  generalize (2 : Rat) ^ 53 = k at *
  generalize (k - 1) = d at *
  constructor
  · apply Rat.le_of_mul_le_mul_right _ p
    grind
  · apply Rat.le_of_mul_le_mul_right _ p
    grind

/-- Four roundings, from the root of `c`, the power of ten `W`, and two
products. -/
theorem chainA (k c W e P q1 q2 m : Rat) (hk : 1 ≤ k) (hc : 0 ≤ c) (hW : 0 ≤ W) (he : 0 ≤ e) (hP : 0 ≤ P)
    (hm : 0 ≤ m)
    (h1 : (k - 1) * (k - 1) * c ≤ k * k * (e * e)) (h2 : (k - 1) * W ≤ k * P)
    (h3 : (k - 1) * (e * P) ≤ k * q1) (h4 : (k - 1) * (q1 * m) ≤ k * q2)
    (hM : k ^ 8 ≤ (k - 1) ^ 8 * (m * m)) : c * (W * W) ≤ q2 * q2 := by
  have k0 : 0 < k := by grind
  have d0 : 0 ≤ k - 1 := by grind
  generalize k - 1 = d at *
  have s1 : d * d * (m * (e * P)) ≤ k * k * q2 := by
    have a := Rat.mul_le_mul_of_nonneg_left h3 (Rat.mul_nonneg d0 hm)
    have b := Rat.mul_le_mul_of_nonneg_left h4 (Rat.le_of_lt k0)
    grind
  have L0 : 0 ≤ d * d * (m * (e * P)) :=
    Rat.mul_nonneg (Rat.mul_nonneg d0 d0) (Rat.mul_nonneg hm (Rat.mul_nonneg he hP))
  have s2 := rat_sq_le _ _ s1 L0
  have dW : 0 ≤ d * W := Rat.mul_nonneg d0 hW
  have s3 := rat_mul_le _ _ _ _ h1 (rat_sq_le _ _ h2 dW)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt k0) (Rat.le_of_lt k0)) (Rat.mul_nonneg he he))
    (Rat.mul_nonneg dW dW)
  have dm : 0 ≤ d * d * d * d * (m * m) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg d0 d0) d0) d0) (Rat.mul_nonneg hm hm)
  have k4 : 0 ≤ k * k * k * k :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt k0) (Rat.le_of_lt k0)) (Rat.le_of_lt k0))
      (Rat.le_of_lt k0)
  have t1 := Rat.mul_le_mul_of_nonneg_left s3 dm
  have t2 := Rat.mul_le_mul_of_nonneg_left s2 k4
  have t3 := Rat.mul_le_mul_of_nonneg_right hM (Rat.mul_nonneg hc (Rat.mul_nonneg hW hW))
  have k8 : 0 < k ^ 8 := Rat.pow_pos k0
  apply Rat.le_of_mul_le_mul_left _ k8
  grind

/-- Three roundings, from the conversion `x` of `N`, its root and a product. -/
theorem chainB (k N x e q m : Rat) (hk : 1 ≤ k) (hN : 0 ≤ N) (he : 0 ≤ e) (hm : 0 ≤ m)
    (h1 : (k - 1) * N ≤ k * x) (h2 : (k - 1) * (k - 1) * x ≤ k * k * (e * e))
    (h3 : (k - 1) * (e * m) ≤ k * q)
    (hM : k ^ 5 ≤ (k - 1) ^ 5 * (m * m)) : N ≤ q * q := by
  have k0 : 0 < k := by grind
  have d0 : 0 ≤ k - 1 := by grind
  generalize k - 1 = d at *
  have s1 := rat_sq_le _ _ h3 (Rat.mul_nonneg d0 (Rat.mul_nonneg he hm))
  have mm := Rat.mul_nonneg hm hm
  have kk := Rat.le_of_lt k0
  have t1 := Rat.mul_le_mul_of_nonneg_left h1
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg d0 d0) d0) d0) mm)
  have t2 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg kk d0) d0) mm)
  have t3 := Rat.mul_le_mul_of_nonneg_left s1 (Rat.mul_nonneg (Rat.mul_nonneg kk kk) kk)
  have t4 := Rat.mul_le_mul_of_nonneg_right hM hN
  have k5 : 0 < k ^ 5 := Rat.pow_pos k0
  apply Rat.le_of_mul_le_mul_left _ k5
  grind

/-- The bounds `fpow10_spec` states of the float that `float_pow10/1` returns
for `s`, on the integers of its exponent and fraction. -/
def fp10Ok (s : Nat) : Bool :=
  match «float_pow10/1» (.integer s) with
  | .ok (.float P) =>
    !P.negative && decide (P.exponent.val ≠ 0) &&
      if 1075 ≤ P.exponent.val then
        decide ((2 ^ 53 - 1) * 10 ^ s ≤ 2 ^ 53 * ((2 ^ 52 + P.fraction.val) * 2 ^ (P.exponent.val - 1075))) &&
          decide (1 ≤ (2 ^ 52 + P.fraction.val) * 2 ^ (P.exponent.val - 1075)) &&
          decide ((2 ^ 52 + P.fraction.val) * 2 ^ (P.exponent.val - 1075) ≤ 10 ^ 141)
      else
        decide ((2 ^ 53 - 1) * 10 ^ s * 2 ^ (1075 - P.exponent.val) ≤ 2 ^ 53 * (2 ^ 52 + P.fraction.val)) &&
          decide (2 ^ (1075 - P.exponent.val) ≤ 2 ^ 52 + P.fraction.val) &&
          decide (2 ^ 52 + P.fraction.val ≤ 10 ^ 141 * 2 ^ (1075 - P.exponent.val))
  | _ => false

set_option exponentiation.threshold 1024 in
theorem fp10Ok_all : ∀ s, s < 141 → fp10Ok s = true := by decide +kernel

/-- A float of a nonzero exponent up to 1075 is its fraction with the hidden
bit over a power of two. -/
theorem fl_mag_small (v : FiniteFloat) (h0 : v.exponent.val ≠ 0) (h : v.exponent.val ≤ 1075) :
    v.magnitude * ((2 ^ (1075 - v.exponent.val) : Nat) : Rat) = (((2 ^ 52 + v.fraction.val : Nat)) : Rat) := by
  have k0 : ((2 ^ (1075 - v.exponent.val) : Nat) : Rat) ≠ 0 := by
    have : 0 < 2 ^ (1075 - v.exponent.val) := Nat.pow_pos (by decide)
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  unfold FiniteFloat.magnitude
  rw [ite_eq_right_of_eq_false _ _ (by simp; omega),
    show Int.ofNat v.exponent.val - 1075 = -((1075 - v.exponent.val : Nat) : Int) by
      simp only [Int.ofNat_eq_natCast]; omega,
    Rat.zpow_neg, Rat.zpow_natCast, Rat.mul_assoc, rat_two_pow, Rat.inv_mul_cancel _ k0, Rat.mul_one,
    Rat.natCast_add]

theorem rat_le_scaled (X Y A K : Nat) (m : Rat) (hK : 0 < K) (hm : m * (K : Rat) = (A : Rat))
    (h : X * K ≤ Y * A) : (X : Rat) ≤ (Y : Rat) * m := by
  have k : (0 : Rat) < (K : Rat) := by exact_mod_cast hK
  apply Rat.le_of_mul_le_mul_right _ k
  rw [Rat.mul_assoc, hm, ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact rat_cast_le h

theorem rat_scaled_le (Y A K : Nat) (m : Rat) (hK : 0 < K) (hm : m * (K : Rat) = (A : Rat))
    (h : A ≤ Y * K) : m ≤ (Y : Rat) := by
  have k : (0 : Rat) < (K : Rat) := by exact_mod_cast hK
  apply Rat.le_of_mul_le_mul_right _ k
  rw [hm, ← Rat.natCast_mul]
  exact rat_cast_le h

/-- `float_pow10/1` is `10 ^ s` within a relative `2 ^ -53`. -/
theorem fpow10_spec (s : Nat) (h2 : s ≤ 140) :
    ∃ P : FiniteFloat, «float_pow10/1» (.integer s) = .ok (.float P) ∧ P.negative = false ∧
      (2 ^ 53 - 1) * ((10 ^ s : Nat) : Rat) ≤ 2 ^ 53 * P.magnitude ∧ 1 ≤ P.magnitude ∧
      P.magnitude ≤ ((10 ^ 141 : Nat) : Rat) := by
  have ok := fp10Ok_all s (by omega)
  unfold fp10Ok at ok
  split at ok
  · rename_i P hP
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
    obtain ⟨⟨hn, h0⟩, hb⟩ := ok
    refine ⟨P, hP, hn, ?_⟩
    have d53 := rat_d53
    have t53 : (2 : Rat) ^ 53 = ((2 ^ 53 : Nat) : Rat) := rat_two_pow 53
    by_cases big : 1075 ≤ P.exponent.val
    · simp only [big, ite_true] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨a, b⟩, c⟩ := hb
      rw [fl_mag_big P big, d53, t53, ← Rat.natCast_mul, ← Rat.natCast_mul]
      exact ⟨rat_cast_le a, rat_cast_le (a := 1) b, rat_cast_le c⟩
    · simp only [big, ite_false] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨a, b⟩, c⟩ := hb
      have hm := fl_mag_small P h0 (by omega)
      have hK : 0 < 2 ^ (1075 - P.exponent.val) := Nat.pow_pos (by decide)
      rw [d53, t53]
      refine ⟨by rw [← Rat.natCast_mul]; exact rat_le_scaled _ _ _ _ _ hK hm a, ?_, rat_scaled_le _ _ _ _ hK hm c⟩
      have := rat_le_scaled 1 1 _ _ _ hK hm (by rw [Nat.one_mul, Nat.one_mul]; exact b)
      have e1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [e1, Rat.one_mul] at this
      exact this
  · cases ok

theorem trunc_floor (v : FiniteFloat) (h : 0 ≤ v.toRat) :
    Erlang.erlang.«trunc/1» (.float v) = .ok (.integer v.toRat.floor) := by
  have n : 0 ≤ v.toRat.num := Rat.num_nonneg.mpr h
  simp only [Erlang.erlang.«trunc/1», Rat.floor_def, Int.tdiv_eq_ediv_of_nonneg n]

/-- A seed at or above the square root of `N` truncates to at least its
integer square root. -/
theorem trunc_seed (q : FiniteFloat) (hq : 0 ≤ q.toRat) (N : Nat) (h : (N : Rat) ≤ q.toRat * q.toRat) :
    ∃ t : Nat, Erlang.erlang.«trunc/1» (.float q) = .ok (.integer t) ∧ Nat.sqrt N ≤ t := by
  have hs : ((Nat.sqrt N : Nat) : Rat) ≤ q.toRat := by
    apply rat_le_of_sq _ _ hq
    have := rat_cast_le (Nat.sqrt_le N)
    rw [Rat.natCast_mul] at this
    exact Std.le_trans this h
  have f1 : ((Nat.sqrt N : Nat) : Int) ≤ q.toRat.floor := Rat.le_floor_iff.mpr (by exact_mod_cast hs)
  refine ⟨q.toRat.floor.toNat, ?_, ?_⟩
  · rw [trunc_floor q hq]; congr 2; omega
  · omega

/-- The float `1.0`. -/
theorem fl_one_mag : (⟨false, 1023, 0⟩ : FiniteFloat).magnitude = 1 := by
  have := fl_mag_1023 ⟨false, 1023, 0⟩ rfl
  have f : (((⟨false, 1023, 0⟩ : FiniteFloat).fraction.val : Nat) : Rat) = 0 := rfl
  rw [f] at this
  clear f
  generalize (⟨false, 1023, 0⟩ : FiniteFloat).magnitude = m at *
  grind

theorem fl_margin_mag : (⟨false, 1023, 4504⟩ : FiniteFloat).magnitude * 4503599627370496 =
    4503599627370496 + 4504 := by
  have := fl_mag_1023 ⟨false, 1023, 4504⟩ rfl
  have f : (((⟨false, 1023, 4504⟩ : FiniteFloat).fraction.val : Nat) : Rat) = 4504 := rfl
  rw [f] at this
  clear f
  generalize (⟨false, 1023, 4504⟩ : FiniteFloat).magnitude = m at *
  grind

set_option exponentiation.threshold 1024 in
/-- A nonnegative integer times `1.0`, a float within a relative `2 ^ -53` of it. -/
theorem fl_int_one (N : Nat) (h1 : 1 ≤ N) (h2 : N ≤ 2 ^ 999) :
    ∃ p : FiniteFloat, Erlang.erlang.«*/2» (.integer N) (.float ⟨false, 1023, 0⟩) = .ok (.float p) ∧
      p.negative = false ∧ (2 ^ 53 - 1) * (N : Rat) ≤ 2 ^ 53 * p.magnitude ∧
      p.magnitude ≤ ((2 ^ 1000 : Nat) : Rat) ∧ (N ≤ 2 ^ 53 → p.magnitude = N) := by
  have bound : ((2 ^ 999 : Nat) : Rat) < 2 ^ 1024 - 2 ^ 970 := by decide +kernel
  obtain ⟨x, hx⟩ := fl_some (FiniteFloat.ofInt_isSome (N : Int)
    (by simp only [Int.natAbs_natCast]; exact Std.lt_of_le_of_lt (Rat.natCast_le_natCast.mpr h2) bound))
  obtain ⟨b1, b2, hn⟩ := FiniteFloat.ofInt_bounds hx
  have xn : x.negative = false := by rw [hn]; simp
  simp only [Int.natAbs_natCast] at b1 b2
  have e53 := rat_e53
  have c249 := rat_cast_le h2
  have e250 : ((2 ^ 1000 : Nat) : Rat) = 2 * ((2 ^ 999 : Nat) : Rat) := by
    rw [← Rat.natCast_ofNat, ← Rat.natCast_mul]
  have n1 := rat_cast_le h1
  have hi : x.magnitude ≤ ((2 ^ 1000 : Nat) : Rat) := by
    simp only [Rat.natCast_ofNat] at n1; grind
  have lo : 1 / 4 ≤ x.magnitude := by simp only [Rat.natCast_ofNat] at n1; grind
  have one := fl_one_mag
  obtain ⟨p, hp, pn, -, -⟩ := fl_mul_spec x ⟨false, 1023, 0⟩ xn rfl
    (by rw [one, Rat.mul_one]; exact lo) (by rw [one, Rat.mul_one]; exact hi)
  have pe := FiniteFloat.mul_exact hp x (by rw [fl_toRat ⟨false, 1023, 0⟩ rfl, one, Rat.mul_one])
  rw [fl_toRat _ pn, fl_toRat _ xn] at pe
  refine ⟨p, fl_mul_int N _ x p hx hp, pn, by rw [pe]; exact b1, by rw [pe]; exact hi, fun small => ?_⟩
  obtain ⟨y, hy, hyv⟩ := FiniteFloat.ofInt_exact (N : Int) (by simp only [Int.natAbs_natCast]; exact small)
  rw [hx] at hy
  cases hy
  rw [pe, ← fl_toRat _ xn, hyv]
  rfl

theorem fl_sqrt_spec (p : FiniteFloat) (pn : p.negative = false) :
    ∃ r : FiniteFloat, Erlang.math.«sqrt/1» (.float p) = .ok (.float r) ∧ r.negative = false ∧
      (2 ^ 53 - 1) * (2 ^ 53 - 1) * p.magnitude ≤ 2 ^ 53 * 2 ^ 53 * (r.magnitude * r.magnitude) ∧
      2 ^ 53 * 2 ^ 53 * (r.magnitude * r.magnitude) ≤ (2 ^ 53 + 1) * (2 ^ 53 + 1) * p.magnitude := by
  cases hs : p.sqrt with
  | none =>
    have := (FiniteFloat.sqrt_eq_none p).mp hs
    rw [fl_toRat _ pn] at this
    have := fl_mag_nonneg p
    grind
  | some r =>
    obtain ⟨rn, -⟩ := FiniteFloat.sqrt_sign hs
    rw [pn] at rn
    obtain ⟨b1, b2⟩ := FiniteFloat.sqrt_bounds hs
    rw [fl_toRat _ pn, fl_toRat _ rn, rat_106] at b1 b2
    exact ⟨r, fl_sqrt p r hs, rn, b1, b2⟩

theorem fl_nonneg_toRat (v : FiniteFloat) (h : v.negative = false) : 0 ≤ v.toRat := by
  rw [fl_toRat _ h]; exact fl_mag_nonneg v

theorem ar_root (c e B : Rat) (hc : 1 / 2 ≤ c) (hcB : c ≤ B)
    (b1 : (2 ^ 53 - 1) * (2 ^ 53 - 1) * c ≤ 2 ^ 53 * 2 ^ 53 * (e * e))
    (b2 : 2 ^ 53 * 2 ^ 53 * (e * e) ≤ (2 ^ 53 + 1) * (2 ^ 53 + 1) * c) :
    1 / 2 * (1 / 2) ≤ e * e ∧ e * e ≤ 2 * B := by
  rw [rat_e53] at b1 b2
  grind

theorem ar_rel (y q L B : Rat) (hy : L ≤ y) (hyB : y ≤ B) (hL : 0 ≤ L)
    (b1 : (2 ^ 53 - 1) * y ≤ 2 ^ 53 * q) (b2 : 2 ^ 53 * q ≤ (2 ^ 53 + 1) * y) :
    L / 2 ≤ q ∧ q ≤ 2 * B := by
  rw [rat_e53] at b1 b2
  grind

theorem ar_lo (y q L : Rat) (hy : L ≤ y) (hL : 0 ≤ L) (b1 : (2 ^ 53 - 1) * y ≤ 2 ^ 53 * q) : L / 2 ≤ q := by
  rw [rat_e53] at b1
  grind

theorem ar_margin (m : Rat) (h : m * 4503599627370496 = 4503599627370496 + 4504) : 1 ≤ m ∧ m ≤ 2 := by
  grind

theorem ar_one_le : (1 : Rat) ≤ 2 ^ 53 := by rw [rat_e53]; grind

theorem ar_half : (0 : Rat) ≤ 1 / 2 ∧ (1 : Rat) / 2 / 2 = 1 / 4 ∧ (1 : Rat) / 2 * 1 = 1 / 2 ∧
    (1 : Rat) / 4 * 1 = 1 / 4 ∧ (0 : Rat) ≤ 1 / 4 ∧ (0 : Rat) ≤ 1 ∧ (1 : Rat) / 4 ≤ 1 / 2 ∧
    (1 : Rat) / 2 ≤ 1 := by
  grind

theorem ar_cast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := Rat.natCast_mul a b

theorem ar_two_cast (a : Nat) : 2 * (a : Rat) = ((2 * a : Nat) : Rat) := by
  rw [Rat.natCast_mul]; rfl

set_option exponentiation.threshold 1024 in
/-- The seed of a coefficient up to `2 ^ 53` from its root and `float_pow10/1`. -/
theorem seedA_spec (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ 2 ^ 53) :
    ∃ p est : FiniteFloat,
      Erlang.erlang.«*/2» (.integer c) (.float ⟨false, 1023, 0⟩) = .ok (.float p) ∧
      Erlang.math.«sqrt/1» (.float p) = .ok (.float est) ∧ 0 ≤ est.toRat ∧
      ∀ s : Nat, s ≤ 140 → ∃ P q1 q2 : FiniteFloat,
        «float_pow10/1» (.integer s) = .ok (.float P) ∧
        Erlang.erlang.«*/2» (.float est) (.float P) = .ok (.float q1) ∧
        Erlang.erlang.«*/2» (.float q1) (.float ⟨false, 1023, 4504⟩) = .ok (.float q2) ∧
        0 ≤ q2.toRat ∧ ((c * 10 ^ (2 * s) : Nat) : Rat) ≤ q2.toRat * q2.toRat := by
  obtain ⟨p, hp, pn, -, -, pe⟩ := fl_int_one c h1 (Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) (by decide)))
  have pe := pe h2
  obtain ⟨est, he, en, eb1, eb2⟩ := fl_sqrt_spec p pn
  refine ⟨p, est, hp, he, fl_nonneg_toRat est en, fun s s2 => ?_⟩
  obtain ⟨P, hP, Pn, Pb, P1, P2⟩ := fpow10_spec s s2
  obtain ⟨h0, h4, h2', h4', h0', h1', h42, h21⟩ := ar_half
  rw [pe] at eb1 eb2
  have n1 : (1 : Rat) ≤ (c : Rat) := rat_cast_le h1
  have em := fl_mag_nonneg est
  have Pm := fl_mag_nonneg P
  obtain ⟨ee_lo, ee_hi⟩ := ar_root (c : Rat) est.magnitude _ (Std.le_trans h21 n1) (rat_cast_le h2) eb1 eb2
  have elo : 1 / 2 ≤ est.magnitude := rat_le_of_sq _ _ em ee_lo
  have ehi : est.magnitude ≤ ((2 ^ 28 : Nat) : Rat) := by
    apply rat_le_of_sq _ _ (rat_cast_nonneg _) (Std.le_trans ee_hi _)
    rw [ar_two_cast, ← ar_cast_mul]; exact rat_cast_le (by decide)
  have eP_lo := rat_mul_le _ _ _ _ elo P1 em h1'
  rw [h2'] at eP_lo
  have eP_hi := rat_mul_le _ _ _ _ ehi P2 (rat_cast_nonneg _) Pm
  rw [← ar_cast_mul] at eP_hi
  have c250 : ((2 ^ 28 * 10 ^ 141 : Nat) : Rat) ≤ ((2 ^ 1000 : Nat) : Rat) := rat_cast_le (by decide)
  obtain ⟨q1, hq1, q1n, q1b1, q1b2⟩ := fl_mul_spec est P en Pn (Std.le_trans h42 eP_lo)
    (Std.le_trans eP_hi c250)
  obtain ⟨q1lo, q1hi⟩ := ar_rel _ _ _ _ eP_lo eP_hi h0 q1b1 q1b2
  rw [h4] at q1lo
  obtain ⟨Mlo, Mhi⟩ := ar_margin _ fl_margin_mag
  have qM_lo := rat_mul_le _ _ _ _ q1lo Mlo (fl_mag_nonneg q1) h1'
  rw [h4'] at qM_lo
  have qM_hi := rat_mul_le _ _ _ _ q1hi Mhi (by rw [ar_two_cast]; exact rat_cast_nonneg _) (fl_mag_nonneg _)
  have c250' : 2 * ((2 ^ 28 * 10 ^ 141 : Nat) : Rat) * 2 ≤ ((2 ^ 1000 : Nat) : Rat) := by
    rw [ar_two_cast, show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← ar_cast_mul]
    exact rat_cast_le (by decide)
  obtain ⟨q2, hq2, q2n, q2b1, -⟩ := fl_mul_spec q1 ⟨false, 1023, 4504⟩ q1n rfl qM_lo
    (Std.le_trans qM_hi c250')
  refine ⟨P, q1, q2, hP, fl_mul _ _ _ hq1, fl_mul _ _ _ hq2, fl_nonneg_toRat q2 q2n, ?_⟩
  rw [fl_toRat _ q2n]
  have hM := (fl_margin _ fl_margin_mag).1
  have ch := chainA (2 ^ 53) (c : Rat) ((10 ^ s : Nat) : Rat) est.magnitude P.magnitude q1.magnitude
    q2.magnitude _ ar_one_le (rat_cast_nonneg c) (rat_cast_nonneg _) em Pm (fl_mag_nonneg _)
    eb1 Pb q1b1 q2b1 hM
  have e : ((c * 10 ^ (2 * s) : Nat) : Rat) = (c : Rat) * (((10 ^ s : Nat) : Rat) * ((10 ^ s : Nat) : Rat)) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, ← Nat.pow_add, show s + s = 2 * s by omega]
  rw [e]; exact ch

set_option exponentiation.threshold 1024 in
/-- The seed of a scaled operand below `10 ^ 300` from its root. -/
theorem seedB_spec (N : Nat) (h1 : 1 ≤ N) (h2 : N < 10 ^ 300) :
    ∃ p est q : FiniteFloat,
      Erlang.erlang.«*/2» (.integer N) (.float ⟨false, 1023, 0⟩) = .ok (.float p) ∧
      Erlang.math.«sqrt/1» (.float p) = .ok (.float est) ∧
      Erlang.erlang.«*/2» (.float est) (.float ⟨false, 1023, 4504⟩) = .ok (.float q) ∧
      0 ≤ q.toRat ∧ (N : Rat) ≤ q.toRat * q.toRat := by
  have h249 : N ≤ 2 ^ 999 := Nat.le_trans (Nat.le_of_lt h2) (by decide)
  obtain ⟨p, hp, pn, pb, phi, -⟩ := fl_int_one N h1 h249
  obtain ⟨est, he, en, eb1, eb2⟩ := fl_sqrt_spec p pn
  obtain ⟨h0, h4, h2', h4', h0', h1', h42, h21⟩ := ar_half
  have n1 : (1 : Rat) ≤ (N : Rat) := rat_cast_le h1
  have em := fl_mag_nonneg est
  have plo := ar_lo _ _ _ n1 h1' pb
  obtain ⟨ee_lo, ee_hi⟩ := ar_root _ est.magnitude _ plo phi eb1 eb2
  have elo : 1 / 2 ≤ est.magnitude := rat_le_of_sq _ _ em ee_lo
  have ehi : est.magnitude ≤ ((2 ^ 501 : Nat) : Rat) := by
    apply rat_le_of_sq _ _ (rat_cast_nonneg _) (Std.le_trans ee_hi _)
    rw [ar_two_cast, ← ar_cast_mul]; exact rat_cast_le (by decide)
  obtain ⟨Mlo, Mhi⟩ := ar_margin _ fl_margin_mag
  have eM_lo := rat_mul_le _ _ _ _ elo Mlo em h1'
  rw [h2'] at eM_lo
  have eM_hi := rat_mul_le _ _ _ _ ehi Mhi (rat_cast_nonneg _) (fl_mag_nonneg _)
  have c250 : ((2 ^ 501 : Nat) : Rat) * 2 ≤ ((2 ^ 1000 : Nat) : Rat) := by
    rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← ar_cast_mul]
    exact rat_cast_le (by decide)
  obtain ⟨q, hq, qn, qb1, -⟩ := fl_mul_spec est ⟨false, 1023, 4504⟩ en rfl (Std.le_trans h42 eM_lo)
    (Std.le_trans eM_hi c250)
  refine ⟨p, est, q, hp, he, fl_mul _ _ _ hq, fl_nonneg_toRat q qn, ?_⟩
  rw [fl_toRat _ qn]
  have hM := (fl_margin _ fl_margin_mag).2
  exact chainB (2 ^ 53) (N : Rat) p.magnitude est.magnitude q.magnitude _ ar_one_le (rat_cast_nonneg N) em
    (fl_mag_nonneg _) pb eb1 qb1 hM

end DecimalLaws
