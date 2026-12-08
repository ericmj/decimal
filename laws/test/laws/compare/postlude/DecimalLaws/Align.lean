module

public import DecimalLaws.Terms
public import DecimalLaws.Digits
public import Elixir.Decimal

@[expose] public section

open Lynx

/-!
The digit count of a positive coefficient as `DigitsOf` states it, and
`add_align/4`, which aligns two coefficients at the smaller exponent.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- `L` is the number of decimal digits of the positive coefficient `c`. -/
theorem coef_length_code (c : Nat) (hc : 1 ≤ c) :
    ∃ L : Nat, «coef_length/1» (.integer c) = .ok (.integer L) ∧ DigitsOf c L :=
  ⟨ndig c, coef_length_nat c, ndig_le c hc, ndig_lt c⟩

/-- `add_align/4` scales the coefficient of the larger exponent to the smaller one. -/
theorem add_align_code (c1 e1 c2 e2 : Int) :
    «add_align/4» (.integer c1) (.integer e1) (.integer c2) (.integer e2) =
      .ok (.tuple #[.integer (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)),
        .integer (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))]) := by
  simp only [«add_align/4», eq_int, gt_int, lt_int, guard_tb, sub_int, Lynx.Except.ok_bind,
    Lynx.Except.pure_eq_ok]
  by_cases h1 : e1 = e2
  · subst h1; simp
  · by_cases h2 : e2 < e1
    · obtain ⟨n, hn⟩ : ∃ n : Nat, e1 - e2 = n := ⟨(e1 - e2).toNat, by omega⟩
      simp only [h1, h2, ↓reduceIte, hn, pow10_nat, Lynx.Except.ok_bind, mul_int]
      simp [show (e2 - e1).toNat = 0 by omega]
    · obtain ⟨n, hn⟩ : ∃ n : Nat, e2 - e1 = n := ⟨(e2 - e1).toNat, by omega⟩
      simp only [h1, h2, show e1 < e2 by omega, ↓reduceIte, hn, pow10_nat, Lynx.Except.ok_bind, mul_int]
      simp [show (e1 - e2).toNat = 0 by omega]

end DecimalLaws
