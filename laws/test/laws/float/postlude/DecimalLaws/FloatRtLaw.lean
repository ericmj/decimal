module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.FloatLawsTest
public import Erlang.program
public import DecimalLaws.Common
public import DecimalLaws.FloatBase
public import DecimalLaws.FloatFast
public import DecimalLaws.FloatGeneral
public import DecimalLaws.FloatRtMath
public import DecimalLaws.FloatRtSpecial
public import DecimalLaws.FloatRtText

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)

/-!
The law `from_float_round_trip`. `from_float/1` reads the shortest text of a
normal float `v` as a decimal of the value `binary_to_float/1` reads from it
(`rt_text`), so `v` is the float nearest that value and `Mid` accepts it
(`rt_mid`). The value lies within the bounds `to_float/1` accepts: by its
midpoints for every float but the largest and the smallest normal one
(`mid_bounds`), and by their texts for those two (`rt_short_max`,
`rt_short_min`). `to_float/1` then returns a float that `Mid` accepts for the
same value (`fast_code`, `general_code`), which has the fields of `v`
(`mid_unique`).
-/

namespace DecimalLaws

set_option exponentiation.threshold 1100

/-- A comparison of decimal values in the natural-number form `check_code` takes. -/
theorem rl_cmp (A B : Nat) (x y : Int) (h : (A : Rat) * 10 ^ x ≤ (B : Rat) * 10 ^ y) :
    A * 10 ^ (x - y).toNat ≤ B * 10 ^ (y - x).toNat := by
  have pos : ∀ z : Int, (0 : Rat) < 10 ^ z := fun z => Rat.zpow_pos (by decide)
  by_cases d : y ≤ x
  · obtain ⟨n, hn⟩ : ∃ n : Nat, x = y + n := ⟨(x - y).toNat, by omega⟩
    subst hn
    rw [Rat.zpow_add (by decide), Rat.zpow_natCast, Rat.mul_comm ((10 : Rat) ^ y),
      ← Rat.mul_assoc] at h
    have h' := Rat.le_of_mul_le_mul_right h (pos y)
    rw [show (y + n - y).toNat = n by omega, show (y - (y + n)).toNat = 0 by omega, Nat.pow_zero,
      Nat.mul_one]
    exact_mod_cast h'
  · obtain ⟨n, hn⟩ : ∃ n : Nat, y = x + n := ⟨(y - x).toNat, by omega⟩
    subst hn
    rw [Rat.zpow_add (by decide), Rat.zpow_natCast, Rat.mul_comm ((10 : Rat) ^ x),
      ← Rat.mul_assoc, Rat.mul_comm (A : Rat)] at h
    rw [Rat.mul_comm ((B : Rat) * 10 ^ n)] at h
    have h' := Rat.le_of_mul_le_mul_left h (pos x)
    rw [show (x - (x + n)).toNat = 0 by omega, show (x + n - x).toNat = n by omega, Nat.pow_zero,
      Nat.mul_one]
    exact_mod_cast h'

open Elixir.Decimal.FloatLawsTest in
/-- The requires of `from_float_round_trip`: a float with a nonzero biased exponent. -/
theorem rl_req {f : Term} (h : «from_float_round_trip:requires/1» f = .ok Term.true) :
    ∃ v : FiniteFloat, f = .float v ∧ v.exponent.val ≠ 0 := by
  simp only [«from_float_round_trip:requires/1», Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨hf, hn⟩ := h
  cases f <;> simp [Erlang.erlang.«is_float/1»] at hf
  rename_i v
  refine ⟨v, rfl, ?_⟩
  obtain ⟨encoded, h0, h1, h2, h3⟩ := Lynx.Term.Bitstring.floatSegment_fields v
  simp only [«normal_float?/1», h0, h1, h2, h3, Lynx.Except.ok_bind, Lynx.Term.Bitstring.extract_some,
    Lynx.Term.Bitstring.matchEnd_bits, List.length_nil] at hn
  intro z
  rw [z] at hn
  simp [Erlang.erlang.«/=/2_integers», Term.false] at hn

/-- The text bytes of `float_to_binary(v, [short])` are `shortBytes v`. -/
theorem rl_bytes (v : FiniteFloat) (bytes : List UInt8)
    (h : Erlang.erlang.«float_to_binary/2» (.float v) (.cons (.atom "short") .nil) =
      .ok (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _))) :
    bytes = Lynx.Conversions.shortBytes v := by
  simp only [Erlang.erlang.«float_to_binary/2», Lynx.Conversions.shortOptions, ite_true,
    Except.ok.injEq, Term.bitstring.injEq, ByteArray.mk.injEq] at h
  have := congrArg Array.toList h.1
  simpa using this.symm

/-- The value of the text, within the bounds `to_float/1` accepts. -/
theorem rl_bounds (v w : FiniteFloat) (bytes : List UInt8) (neg : Bool) (M : Nat) (K : Int)
    (hb : bytes = Lynx.Conversions.shortBytes v) (hp : Lynx.Conversions.parseFloat bytes = some (neg, M, K))
    (fields : v.exponent = w.exponent ∧ v.fraction = w.fraction) (mid : Mid ((M : Rat) * 10 ^ K) w) :
    (22250738585072014 : Rat) * 10 ^ (-324 : Int) ≤ (M : Rat) * 10 ^ K ∧
      (M : Rat) * 10 ^ K ≤ (17976931348623158 : Rat) * 10 ^ (292 : Int) := by
  obtain ⟨b, ⟨E, hE⟩, ⟨F, hF⟩⟩ := v
  obtain ⟨fe, ff⟩ := fields
  by_cases mx : w.exponent.val = 2046 ∧ w.fraction.val = 2 ^ 52 - 1
  · have : E = 2046 := by rw [← mx.1, ← fe]
    subst this
    have : F = 2 ^ 52 - 1 := by rw [← mx.2, ← ff]
    subst this
    rw [hb, rt_short_max] at hp
    cases b
    · have : Lynx.Conversions.parseFloat
          [49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52, 56, 54, 50, 51, 49, 53, 55, 101, 51, 48, 56] =
            some (false, 17976931348623157, 292) := by decide
      simp only [Bool.false_eq_true, ite_false, List.nil_append, this, Option.some.injEq,
        Prod.mk.injEq] at hp
      obtain ⟨-, rfl, rfl⟩ := hp
      constructor <;> decide +kernel
    · have : Lynx.Conversions.parseFloat
          [45, 49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52, 56, 54, 50, 51, 49, 53, 55, 101, 51, 48, 56] =
            some (true, 17976931348623157, 292) := by decide
      simp only [ite_true, List.cons_append, List.nil_append, this, Option.some.injEq,
        Prod.mk.injEq] at hp
      obtain ⟨-, rfl, rfl⟩ := hp
      constructor <;> decide +kernel
  by_cases mn : w.exponent.val = 1 ∧ w.fraction.val = 0
  · have : E = 1 := by rw [← mn.1, ← fe]
    subst this
    have : F = 0 := by rw [← mn.2, ← ff]
    subst this
    rw [hb, rt_short_min] at hp
    cases b
    · have : Lynx.Conversions.parseFloat
          [50, 46, 50, 50, 53, 48, 55, 51, 56, 53, 56, 53, 48, 55, 50, 48, 49, 52, 101, 45, 51, 48, 56] =
            some (false, 22250738585072014, -324) := by decide
      simp only [Bool.false_eq_true, ite_false, List.nil_append, this, Option.some.injEq,
        Prod.mk.injEq] at hp
      obtain ⟨-, rfl, rfl⟩ := hp
      constructor <;> decide +kernel
    · have : Lynx.Conversions.parseFloat
          [45, 50, 46, 50, 50, 53, 48, 55, 51, 56, 53, 56, 53, 48, 55, 50, 48, 49, 52, 101, 45, 51, 48, 56] =
            some (true, 22250738585072014, -324) := by decide
      simp only [ite_true, List.cons_append, List.nil_append, this, Option.some.injEq,
        Prod.mk.injEq] at hp
      obtain ⟨-, rfl, rfl⟩ := hp
      constructor <;> decide +kernel
  exact mid_bounds _ w mid mx mn

open Elixir.Decimal.FloatLawsTest in
theorem from_float_round_trip (f : Term) (requires : «from_float_round_trip:requires/1» f = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «from_float_round_trip:ensures/1» Erlang.program.fun_table depth f) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨v, rfl, normal⟩ := rl_req requires
  obtain ⟨bytes, neg, M, K, m, k, hfb, hparse, hsci, hfrom, hval⟩ := rt_text v
  have lt := FiniteFloat.ofScientific_lt hsci
  -- The float of the positive value, which `v` is up to its sign.
  obtain ⟨w, hw, hv⟩ : ∃ w : FiniteFloat, FiniteFloat.ofScientific false M K = some w ∧
      v = (if neg then { w with negative := !w.negative } else w) := by
    cases neg
    · exact ⟨v, hsci, rfl⟩
    · obtain ⟨w, hw⟩ : ∃ w, FiniteFloat.ofScientific false M K = some w := by
        have := FiniteFloat.ofScientific_isSome false M K lt
        cases h : FiniteFloat.ofScientific false M K with
        | none => rw [h] at this; cases this
        | some w => exact ⟨w, rfl⟩
      have := FiniteFloat.ofScientific_neg hw
      rw [hsci] at this
      exact ⟨w, hw, Option.some.inj this⟩
  have fields : v.exponent = w.exponent ∧ v.fraction = w.fraction := by
    cases neg <;> simp only [hv] <;> exact ⟨rfl, rfl⟩
  have near := FiniteFloat.ofScientific_nearest hw
  simp only [Bool.false_eq_true, ite_false] at near
  have nonneg : (0 : Rat) ≤ (M : Rat) * 10 ^ K :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.zpow_pos (by decide)))
  obtain ⟨wneg, midw⟩ := rt_mid _ w nonneg lt (by rw [← fields.1]; exact normal) near
  have vneg : v.negative = neg := by
    cases neg <;> simp [hv, wneg]
  obtain ⟨blo, bhi⟩ := rl_bounds v w bytes neg M K (rl_bytes v bytes hfb) hparse fields midw
  have dv : dval m k = (M : Rat) * 10 ^ K := hval
  rw [← dv] at blo bhi midw
  have m1 : 1 ≤ m := by
    have := mid_pos _ w midw
    apply Nat.pos_of_ne_zero
    intro z
    simp [dval, z] at this
  have lo := rl_cmp 22250738585072014 m (-324) k blo
  have hi := rl_cmp m 17976931348623158 k 292 bhi
  rw [show k - -324 = k + 324 by omega] at lo
  refine from_depth_one fun n => ?_
  have hs : (if neg then (-1 : Int) else 1) = 1 ∨ (if neg then (-1 : Int) else 1) = -1 := by
    cases neg <;> simp
  have tf : ∃ g : FiniteFloat,
      Elixir.Decimal.«to_float/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
          (dec (if neg then -1 else 1) m k) = .ok (.float g) ∧
        g.negative = decide ((if neg then (-1 : Int) else 1) = -1) ∧ Mid (dval m k) g := by
    by_cases fast : m ≤ 2 ^ 53 ∧ -22 ≤ k ∧ k ≤ 22
    · exact fast_code _ _ hs m k m1 fast.1 fast.2.1 fast.2.2
    · exact general_code _ _ (ofTable_inner _ n) _ hs m k m1 fast lo hi
  obtain ⟨g, hg, gneg, midg⟩ := tf
  have same : g = v := by
    obtain ⟨ge, gf⟩ := mid_unique _ g w midg midw
    have gn : g.negative = v.negative := by rw [gneg, vneg]; cases neg <;> decide
    obtain ⟨gn', ge', gf'⟩ := g
    obtain ⟨vn', ve', vf'⟩ := v
    simp only at gn ge gf fields
    rw [gn, ge, gf, ← fields.1, ← fields.2]
  simp only [Lynx.apply_eq, «from_float_round_trip:ensures/1», hfrom, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, hg, same, Erlang.erlang.«=:=/2_self», Lynx.sequential_ok]

end DecimalLaws
