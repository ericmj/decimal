module

public import Lynx
public import Elixir.DecimalLaws
public import Elixir.Decimal.PrecisionLawsTest
public import DecimalLaws.PrecSpec
public import DecimalLaws.PrecDivModel
public import DecimalLaws.Finite

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The division helpers of the precision laws as arithmetic: `divided_to/4` is
`divQ` of the dividend scaled to more than `P` quotient digits
(`divided_to_spec`), and `same_value?/3` holds of a decimal of fewer than
`10 ^ P` coefficient with the value of the expected tuple (`same_value_spec`).
-/

namespace DecimalLaws

open Elixir.Decimal.PrecisionLawsTest

theorem divided_increment (m : Mode) (s : Int) (kept part whole : Nat) :
    «divided_increment?/5» (.atom m.name) (.integer s) (.integer kept) (.integer part) (.integer whole) =
      .ok (boolT (incL m s kept part whole)) := by
  cases m
  · rfl
  all_goals
    simp only [Mode.name]; rw [«divided_increment?/5»]
    simp only [incL, cmp_gt, cmp_ge, cmp_eq, Erlang.erlang.«*/2_integers», Lynx.Except.ok_bind,
      andAlso_bool, orElse_bool, rem2_nat kept]
    apply boolT_ok_congr; simp <;> omega

/-- The power of ten `divided_to/4` scales the dividend by. -/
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

theorem divided_to_spec (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (P : Nat) (m : Mode)
    (h1 : 1 ≤ c1) (h2 : 1 ≤ c2) :
    «divided_to/4» (.tuple #[.integer s1, .integer c1, .integer e1]) (.tuple #[.integer s2, .integer c2, .integer e2])
      (.integer P) (.atom m.name) =
      .ok (.tuple #[.integer (divQ P m (s1 * s2) (c1 * 10 ^ divScale P c1 c2) c2 (e1 - e2 - divScale P c1 c2)).1,
        .integer (divQ P m (s1 * s2) (c1 * 10 ^ divScale P c1 c2) c2 (e1 - e2 - divScale P c1 c2)).2.1,
        .integer (divQ P m (s1 * s2) (c1 * 10 ^ divScale P c1 c2) c2 (e1 - e2 - divScale P c1 c2)).2.2]) := by
  have big := divScale_big P c1 c2 h1 h2
  rw [«divided_to/4»]
  have sc : max (0 : Int) ((P : Int) + ndig c2 - ndig c1 + 2) = (divScale P c1 c2 : Int) := by
    unfold divScale; omega
  simp only [test_digitsA, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»,
    Erlang.erlang.«-/2_integers», max_int, sc, test_pow10]
  generalize divScale P c1 c2 = k at *
  have e1' : (c1 : Int) * 10 ^ k = ((c1 * 10 ^ k : Nat) : Int) := by simp
  have c20 : c2 ≠ 0 := by omega
  rw [e1', div_nat _ _ c20, rem_nat _ _ c20]
  simp only [Lynx.Except.ok_bind, test_digitsA]
  generalize hA : c1 * 10 ^ k = A at *
  have nd : P + 2 ≤ ndig (A / c2) := by
    have := ndig_mono big
    rw [ndig_eq (10 ^ (P + 1)) (P + 2) (one_le_pow10 _) (by simp) (Nat.pow_lt_pow_right (by omega) (by omega))]
      at this
    exact this
  obtain ⟨d, hd⟩ : ∃ d : Nat, (ndig (A / c2) : Int) - P = d := ⟨ndig (A / c2) - P, by omega⟩
  have hd' : ndig (A / c2) - P = d := by omega
  simp only [Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
  rw [hd, test_pow10]
  have pd : 10 ^ d ≠ 0 := by simp
  have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
  rw [e10]
  simp only [Lynx.Except.ok_bind, div_nat _ _ pd, rem_nat _ _ pd, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers»]
  have part : ((A / c2 % 10 ^ d : Nat) : Int) * c2 + ((A % c2 : Nat) : Int) =
      ((A / c2 % 10 ^ d * c2 + A % c2 : Nat) : Int) := by simp
  have whole : ((10 ^ d : Nat) : Int) * c2 = ((10 ^ d * c2 : Nat) : Int) := by simp
  rw [part, whole, divided_increment]
  simp only [Lynx.Except.ok_bind, isMember_bool]
  unfold divQ divF finQ
  rw [hd']
  generalize incL m (s1 * s2) (A / c2 / 10 ^ d) (A / c2 % 10 ^ d * c2 + A % c2) (10 ^ d * c2) = inc
  obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, A / c2 / 10 ^ d + (if inc = true then 1 else 0) = q1 := ⟨_, rfl⟩
  have sig : Lynx.Except.guard (Except.ok (boolT (!inc)))
      (fun _ => pure (Term.integer ((A / c2 / 10 ^ d : Nat) : Int)))
      (fun _ => Except.ok (Term.integer (((A / c2 / 10 ^ d : Nat) : Int) + 1))) =
      Except.ok (Term.integer q1) := by
    rw [← hq1]; cases inc <;> simp [boolT, Lynx.Except.guard_ok]
  rw [sig, hq1]
  have p10 : ((10 : Int) ^ P) = ((10 ^ P : Nat) : Int) := by simp
  simp only [Lynx.Except.ok_bind, test_pow10, p10, cmp_eq, Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«+/2_integers»]
  by_cases top : q1 = 10 ^ P
  · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = true := by simp [top]
    rw [top']
    simp only [boolT_true, div10_nat, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», top, ite_true]
    subst top
    simp
  · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = false := by simp; omega
    rw [top']
    simp only [boolT_false, Lynx.Except.ok_bind, top, ite_false]
    simp

theorem value_compare_eq (s c e s' c' e' : Int)
    (h : s * c * 10 ^ (e - min e e').toNat = s' * c' * 10 ^ (e' - min e e').toNat) :
    Elixir.DecimalLaws.«value_compare/2» (dec s c e) (dec s' c' e') = .ok (.atom "eq") := by
  rw [Elixir.DecimalLaws.«value_compare/2»]
  simp only [dec_keys4, min_int, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
  rw [show e - min e e' = (((e - min e e').toNat : Nat) : Int) by omega,
    show e' - min e e' = (((e' - min e e').toNat : Nat) : Int) by omega, test_pow10, test_pow10]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», h]
  rw [Elixir.DecimalLaws.«integer_compare/2»]
  simp [cmp_lt, cmp_gt, Lynx.Except.guard_ok]

theorem same_value_spec (s : Int) (c : Nat) (e s' : Int) (c' : Nat) (e' : Int) (P : Nat) (hc : c < 10 ^ P)
    (h : s * c * 10 ^ (e - min e e').toNat = s' * c' * 10 ^ (e' - min e e').toNat) :
    «same_value?/3» (dec s c e) (.tuple #[.integer s', .integer c', .integer e']) (.integer P) = .ok Term.true := by
  rw [«same_value?/3»]
  have hc' : (c : Int) < 10 ^ P := by exact_mod_cast hc
  simp only [dec_keys_coef, test_pow10, Lynx.Except.ok_bind, cmp_lt, hc', decide_true, boolT_true,
    Lynx.Except.andAlso_true, decimal_tuple, value_compare_eq _ _ _ _ _ _ h]
  rfl

end DecimalLaws
