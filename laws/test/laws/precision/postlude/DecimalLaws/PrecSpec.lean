module

public import Lynx
public import Elixir.DecimalLaws
public import Elixir.Decimal.PrecisionLawsTest
public import DecimalLaws.Pow10
public import DecimalLaws.AnyCode
public import DecimalLaws.Pure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The helpers of the precision laws as arithmetic: `rounded_to/3` is `rndL`,
`normal_at?/1` bounds the adjusted exponent by emin and emax, and a rounding
mode the laws accept is the atom of a `Mode`.
-/

namespace DecimalLaws

open Elixir.Decimal.PrecisionLawsTest

theorem test_digitsA (c : Nat) : Elixir.DecimalLaws.«digits/1» (.integer c) = .ok (.integer (ndig c)) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [Elixir.DecimalLaws.«digits/1».eq_def]
    by_cases h : c < 10
    · have h' : (c : Int) < 10 := by omega
      have nd : ndig c = 1 := by rw [ndig, ite_eq_left_of_eq_true _ _ (eq_true h)]
      simp only [cmp_lt, h', decide_true, boolT_true, Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok, nd]
      rfl
    · have h' : ¬ (c : Int) < 10 := by omega
      have hdiv : (c : Int) / 10 = ((c / 10 : Nat) : Int) := by omega
      simp only [cmp_lt, h', decide_false, boolT_false, Lynx.Except.guard_ok,
        Erlang.erlang.«div/2_nonneg» _ _ (by omega : (0 : Int) ≤ c) (by omega : (10 : Int) ≠ 0), hdiv,
        ih (c / 10) (by omega), Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»]
      have nd : ndig c = ndig (c / 10) + 1 := by rw [ndig, ite_eq_right_of_eq_false _ _ (eq_false h)]
      rw [nd]; simp; omega

theorem mode_spec {mode : Term}
    (h : mode.isMember [Term.atom "down", Term.atom "half_up", Term.atom "half_even", Term.atom "ceiling",
      Term.atom "floor", Term.atom "half_down", Term.atom "up"] = Term.true) :
    ∃ m : Mode, mode = .atom m.name := by
  cases mode <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
    Term.Compare.compareStep] at h
  rename_i a
  simp only [Term.atom.injEq]
  by_cases h1 : a = "down"
  · subst h1; exact ⟨.down, rfl⟩
  by_cases h2 : a = "half_up"
  · subst h2; exact ⟨.half_up, rfl⟩
  by_cases h3 : a = "half_even"
  · subst h3; exact ⟨.half_even, rfl⟩
  by_cases h4 : a = "ceiling"
  · subst h4; exact ⟨.ceiling, rfl⟩
  by_cases h5 : a = "floor"
  · subst h5; exact ⟨.floor, rfl⟩
  by_cases h6 : a = "half_down"
  · subst h6; exact ⟨.half_down, rfl⟩
  have h7 := h h1 h2 h3 h4 h5 h6
  subst h7; exact ⟨.up, rfl⟩

theorem law_increment (m : Mode) (s : Int) (kept rest unit : Nat) :
    «increment?/5» (.atom m.name) (.integer s) (.integer kept) (.integer rest) (.integer unit) =
      .ok (boolT (incL m s kept rest unit)) := by
  cases m
  · rfl
  all_goals
    simp only [Mode.name]; rw [«increment?/5»]
    simp only [incL, cmp_gt, cmp_ge, cmp_eq, Erlang.erlang.«*/2_integers», Lynx.Except.ok_bind,
      andAlso_bool, orElse_bool, rem2_nat kept]
    apply boolT_ok_congr; simp <;> omega

theorem rounded_to_spec (s : Int) (c : Nat) (e : Int) (P : Nat) (m : Mode) :
    «rounded_to/3» (.tuple #[.integer s, .integer c, .integer e]) (.integer P) (.atom m.name) =
      .ok (.tuple #[.integer (rndL P m s c e).1, .integer (rndL P m s c e).2.1, .integer (rndL P m s c e).2.2]) := by
  rw [«rounded_to/3»]
  simp only [test_digitsA, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», cmp_gt]
  unfold rndL
  by_cases big : P < ndig c
  · obtain ⟨d, hd⟩ : ∃ d : Nat, (ndig c : Int) - P = d := ⟨ndig c - P, by omega⟩
    have hd' : ndig c - P = d := by omega
    have big' : (0 : Int) < d := by omega
    rw [hd]
    have pd : 10 ^ d ≠ 0 := by simp
    have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
    simp only [big', decide_true, boolT_true, guard_true, test_pow10, e10, div_nat c (10 ^ d) pd,
      rem_nat c (10 ^ d) pd, law_increment, isMember_bool, Lynx.Except.ok_bind, ite_true, big, hd']
    generalize incL m s (c / 10 ^ d) (c % 10 ^ d) (10 ^ d) = inc
    obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, c / 10 ^ d + (if inc = true then 1 else 0) = q1 := ⟨_, rfl⟩
    have sig : Lynx.Except.guard (Except.ok (boolT (!inc)))
        (fun _ => pure (Term.integer ((c / 10 ^ d : Nat) : Int)))
        (fun _ => Erlang.erlang.«+/2» (Term.integer ((c / 10 ^ d : Nat) : Int)) (Term.integer 1)) =
        Except.ok (Term.integer q1) := by
      rw [← hq1]; cases inc <;> simp [boolT, Lynx.Except.guard_ok]
    rw [sig, hq1]
    have p10 : ((10 : Int) ^ P) = ((10 ^ P : Nat) : Int) := by simp
    simp only [Lynx.Except.ok_bind, test_pow10, p10, cmp_eq]
    by_cases top : q1 = 10 ^ P
    · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = true := by simp [top]
      rw [top']
      simp only [boolT_true, div10_nat, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», top, ite_true]
      subst top
      simp
    · have top' : decide ((q1 : Int) = ((10 ^ P : Nat) : Int)) = false := by simp; omega
      rw [top']
      simp only [boolT_false, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», top, ite_false]
      simp
  · have big' : ¬ (0 : Int) < (ndig c : Int) - P := by omega
    simp [big', big, boolT, Lynx.Except.guard_ok]

theorem normal_at_spec (s : Int) (c : Nat) (e : Int)
    (h : «normal_at?/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok Term.true) :
    -6143 ≤ e + ndig c - 1 ∧ e + ndig c - 1 ≤ 6144 := by
  simp only [«normal_at?/1», test_digitsA, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»,
    Erlang.erlang.«-/2_integers», cmp_ge, cmp_le, andAlso_bool] at h
  by_cases a : -6143 ≤ e + ndig c - 1 <;> by_cases b : e + ndig c - 1 ≤ 6144 <;> simp [a, b] at h
  exact ⟨a, b⟩

end DecimalLaws
