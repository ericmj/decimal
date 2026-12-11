module

public import Lynx
public import Elixir.DecimalLaws
public import Elixir.Decimal.SignalsLawsTest
public import DecimalLaws.Pow10
public import DecimalLaws.SigSpec

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The division helpers of the flags laws as arithmetic: `div_scale/2` is
`divScale`, which scales the dividend to a quotient of more than 35 digits
(`divScale_big`), `quotient/2` is the integer quotient of the scaled dividend
(`quotient_spec`), and `expected_div_flags/2` lists `expDF` (`expected_div_spec`).
-/

namespace DecimalLaws

open Elixir.Decimal.SignalsLawsTest

/-- The power of ten `div_scale/2` scales the dividend by, at precision `P`. -/
def divScale (P c1 c2 : Nat) : Nat := (max 0 ((P : Int) + ndig c2 - ndig c1 + 2)).toNat

/-- The scaled dividend has a quotient of more than `P + 1` digits. -/
theorem divScale_big (P c1 c2 : Nat) (h1 : 1 ≤ c1) (h2 : 1 ≤ c2) :
    10 ^ (P + 1) ≤ c1 * 10 ^ divScale P c1 c2 / c2 := by
  have l1 := ndig_le c1 h1
  have l2 := ndig_lt c2
  rw [Nat.le_div_iff_mul_le (by omega)]
  have a : 10 ^ (P + 1 + ndig c2) ≤ c1 * 10 ^ divScale P c1 c2 := by
    calc 10 ^ (P + 1 + ndig c2) ≤ 10 ^ (ndig c1 - 1 + divScale P c1 c2) :=
          Nat.pow_le_pow_right (by omega) (by unfold divScale; omega)
      _ = 10 ^ (ndig c1 - 1) * 10 ^ divScale P c1 c2 := Nat.pow_add _ _ _
      _ ≤ c1 * 10 ^ divScale P c1 c2 := Nat.mul_le_mul_right _ l1
  have b : 10 ^ (P + 1) * c2 ≤ 10 ^ (P + 1) * 10 ^ ndig c2 := Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.pow_add] at b
  omega

/-- The scaled quotient has at least 36 digits. -/
theorem divScale_digits (c1 c2 : Nat) (h1 : 1 ≤ c1) (h2 : 1 ≤ c2) :
    36 ≤ ndig (c1 * 10 ^ divScale 34 c1 c2 / c2) := by
  have big := divScale_big 34 c1 c2 h1 h2
  generalize c1 * 10 ^ divScale 34 c1 c2 / c2 = Q at *
  generalize hT : 10 ^ (34 + 1) = T at big
  have lt : T < 10 ^ ndig Q := Nat.lt_of_le_of_lt big (ndig_lt Q)
  rw [← hT] at lt
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp lt
  omega

theorem div_scale_spec (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    «div_scale/2» (.tuple #[.integer s1, .integer c1, .integer e1]) (.tuple #[.integer s2, .integer c2, .integer e2]) =
      .ok (.integer (divScale 34 c1 c2)) := by
  simp only [«div_scale/2», test_digitsS, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»,
    Erlang.erlang.«-/2_integers», max_int]
  congr 2
  unfold divScale
  omega

theorem quotient_spec (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (h2 : c2 ≠ 0) :
    «quotient/2» (.tuple #[.integer s1, .integer c1, .integer e1]) (.tuple #[.integer s2, .integer c2, .integer e2]) =
      .ok (.tuple #[.integer (s1 * s2), .integer (c1 * 10 ^ divScale 34 c1 c2 / c2 : Nat),
        .integer (e1 - e2 - divScale 34 c1 c2)]) := by
  rw [«quotient/2»]
  have e10 : ((c1 : Int) * (10 : Int) ^ divScale 34 c1 c2) = ((c1 * 10 ^ divScale 34 c1 c2 : Nat) : Int) := by simp
  simp only [div_scale_spec, test_pow10, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», e10, div_nat _ _ h2,
    Erlang.erlang.«-/2_integers», Lynx.Except.pure_eq_ok]

/-- The flags `expected_div_flags/2` lists for nonzero coefficients `A` and `B`. -/
def expDF (A B : Nat) : List String :=
  if A * 10 ^ divScale 34 A B % B ≠ 0 ∨
      A * 10 ^ divScale 34 A B / B % 10 ^ (ndig (A * 10 ^ divScale 34 A B / B) - 34) ≠ 0 then
    ["inexact", "rounded"]
  else if divScale 34 A B < ndig (A * 10 ^ divScale 34 A B / B) - 34 then ["rounded"]
  else []

theorem expected_div_spec (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (h1 : 1 ≤ c1) (h2 : 1 ≤ c2) :
    «expected_div_flags/2» (.tuple #[.integer s1, .integer c1, .integer e1])
      (.tuple #[.integer s2, .integer c2, .integer e2]) = .ok (atoms (expDF c1 c2)) := by
  have nd := divScale_digits c1 c2 h1 h2
  rw [«expected_div_flags/2»]
  have e10 : ((c1 : Int) * (10 : Int) ^ divScale 34 c1 c2) = ((c1 * 10 ^ divScale 34 c1 c2 : Nat) : Int) := by simp
  simp only [div_scale_spec, quotient_spec _ _ _ _ _ _ (by omega : c2 ≠ 0), Lynx.Except.ok_bind, test_digitsS,
    Erlang.erlang.«-/2_integers», test_pow10, Erlang.erlang.«*/2_integers», e10, rem_nat _ _ (by omega : c2 ≠ 0)]
  unfold expDF
  generalize divScale 34 c1 c2 = S at *
  generalize c1 * 10 ^ S / c2 = Q at *
  obtain ⟨d, hd⟩ : ∃ d : Nat, (ndig Q : Int) - 34 = d := ⟨ndig Q - 34, by omega⟩
  have hd' : ndig Q - 34 = d := by omega
  have e10' : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
  simp only [hd, hd', test_pow10, e10', rem_nat Q (10 ^ d) (by simp), cmp_ne, Lynx.Except.ok_bind, orElse_bool,
    cmp_gt]
  by_cases r1 : c1 * 10 ^ S % c2 = 0
  · by_cases r2 : Q % 10 ^ d = 0
    · have r1' : ((c1 * 10 ^ S % c2 : Nat) : Int) = 0 := by omega
      have r2' : ((Q % 10 ^ d : Nat) : Int) = 0 := by omega
      simp only [r1, r2, r1', r2', decide_true, Bool.not_true, Bool.false_or, boolT_false, ne_eq,
        not_true_eq_false, or_self, ite_false]
      by_cases g : S < d
      · have g' : (S : Int) < d := by omega
        simp [g, g', boolT, atoms]
      · have g' : ¬ (S : Int) < d := by omega
        simp [g, g', boolT, atoms]
    · have r1' : ((c1 * 10 ^ S % c2 : Nat) : Int) = 0 := by omega
      have r2' : ¬ ((Q % 10 ^ d : Nat) : Int) = 0 := by omega
      simp only [r1, r2, r1', r2', decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_or,
        boolT_true, ne_eq, not_false_eq_true, or_true, ite_true]
      rfl
  · have r1' : ¬ ((c1 * 10 ^ S % c2 : Nat) : Int) = 0 := by omega
    simp only [r1, r1', decide_false, Bool.not_false, Bool.true_or, boolT_true, ne_eq, not_false_eq_true,
      true_or, ite_true]
    rfl

end DecimalLaws
