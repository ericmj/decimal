module

public import Lynx
public import Elixir.Decimal.RangeLawsTest
public import Elixir.DecimalLaws
public import DecimalLaws.Common
public import DecimalLaws.Digits
public import DecimalLaws.Ctx
public import DecimalLaws.Pure
public import DecimalLaws.Pow10
public import DecimalLaws.AnyCode
public import DecimalLaws.AnyModel
public import DecimalLaws.RangeModel

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The test helper `fit/1` computes the model `fitV`/`fitF` (`fit_spec`):
`digits/1` is `ndig`, `rounded/1` is `rndF`, `round_off/2` is `rq` and
`inexact?/2` says whether the dropped digits are nonzero.
-/

namespace DecimalLaws

theorem fit_digits (c : Nat) : Elixir.DecimalLaws.«digits/1» (.integer c) = .ok (.integer (ndig c)) := by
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

/-- `rounded/1` is `rndF`, stated on the tuple form the clause patterns of
`fit/1` bind. -/
theorem fit_rounded (s : Int) (c : Nat) (e : Int) :
    Elixir.DecimalLaws.«rounded/1» (.tuple ⟨[.integer s, .integer c, .integer e]⟩) =
      .ok (.tuple ⟨[.integer (rndF s c e).1, .integer (rndF s c e).2.1, .integer (rndF s c e).2.2]⟩) := by
  rw [Elixir.DecimalLaws.«rounded/1»]
  simp only [fit_digits, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», cmp_gt]
  unfold rndF rndL incL
  by_cases big : 34 < ndig c
  · have big' : (0 : Int) < ndig c - 34 := by omega
    obtain ⟨d, hd⟩ : ∃ d : Nat, (ndig c : Int) - 34 = d := ⟨ndig c - 34, by omega⟩
    have hd' : ndig c - 34 = d := by omega
    rw [hd] at big' ⊢
    have pd := pow10_posA d
    have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
    simp only [big', decide_true, boolT_true, Lynx.Except.guard_ok, test_pow10, e10, div_nat c (10 ^ d) (by omega),
      rem_nat c (10 ^ d) (by omega), Erlang.erlang.«*/2_integers», cmp_ge, ite_true, big, hd', Lynx.Except.ok_bind]
    by_cases up : 10 ^ d ≤ 2 * (c % 10 ^ d)
    · have up' : ((10 ^ d : Nat) : Int) ≤ 2 * ((c % 10 ^ d : Nat) : Int) := by exact_mod_cast up
      simp only [up', up, decide_true, boolT_true, ite_true, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        Erlang.erlang.«+/2_integers», cmp_eq]
      by_cases top : c / 10 ^ d + 1 = 10 ^ 34
      · have top' : ((c / 10 ^ d : Nat) : Int) + 1 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
      · have top' : ¬ ((c / 10 ^ d : Nat) : Int) + 1 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
    · have up' : ¬ ((10 ^ d : Nat) : Int) ≤ 2 * ((c % 10 ^ d : Nat) : Int) := by exact_mod_cast up
      simp only [up', up, decide_false, boolT_false, ite_false, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        Erlang.erlang.«+/2_integers», cmp_eq]
      by_cases top : c / 10 ^ d + 0 = 10 ^ 34
      · have top' : ((c / 10 ^ d : Nat) : Int) + 0 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
      · have top' : ¬ ((c / 10 ^ d : Nat) : Int) + 0 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
  · have big' : ¬ (0 : Int) < ndig c - 34 := by omega
    have big'' : ¬ (34 : Int) < ndig c := by omega
    simp [big', big'', big, boolT, Lynx.Except.guard_ok]

theorem rndF_sign (s : Int) (c : Nat) (e : Int) : (rndF s c e).1 = s := by
  unfold rndF rndL
  split
  · split <;> split <;> rfl
  · rfl

theorem fit_round_off (c d : Nat) :
    Elixir.Decimal.RangeLawsTest.«round_off/2» (.integer c) (.integer d) = .ok (.integer (rq c d)) := by
  rw [Elixir.Decimal.RangeLawsTest.«round_off/2».eq_def]
  by_cases d0 : d = 0
  · subst d0; simp [rq, Nat.mod_one]
  · have pd := pow10_posA d
    have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
    split
    · rename_i h; simp at h; omega
    · simp only [test_pow10, e10, div_nat c (10 ^ d) (by omega), rem_nat c (10 ^ d) (by omega), Lynx.Except.ok_bind,
        Erlang.erlang.«*/2_integers», cmp_ge]
      unfold rq
      by_cases up : 10 ^ d ≤ 2 * (c % 10 ^ d)
      · have up' : ((10 ^ d : Nat) : Int) ≤ 2 * ((c % 10 ^ d : Nat) : Int) := by exact_mod_cast up
        simp only [up, up', decide_true, boolT_true, ite_true, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
          Erlang.erlang.«+/2_integers»]
        push_cast; rfl
      · have up' : ¬ ((10 ^ d : Nat) : Int) ≤ 2 * ((c % 10 ^ d : Nat) : Int) := by exact_mod_cast up
        simp only [up, up', decide_false, boolT_false, ite_false, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
          Erlang.erlang.«+/2_integers»]
        push_cast; rfl

theorem fit_inexact (c d : Nat) :
    Elixir.Decimal.RangeLawsTest.«inexact?/2» (.integer c) (.integer d) =
      .ok (boolT (decide (c % 10 ^ d ≠ 0))) := by
  rw [Elixir.Decimal.RangeLawsTest.«inexact?/2».eq_def]
  by_cases d0 : d = 0
  · subst d0; simp [Nat.mod_one]
  · have pd := pow10_posA d
    have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
    split
    · rename_i h; simp at h; omega
    · simp only [test_pow10, e10, rem_nat c (10 ^ d) (by omega), Lynx.Except.ok_bind, cmp_ne]
      by_cases z : c % 10 ^ d = 0
      · have z' : ((c % 10 ^ d : Nat) : Int) = 0 := by omega
        simp only [z, Int.natCast_zero, Int.ofNat_zero, decide_true, Bool.not_true, ne_eq, not_true_eq_false, decide_false]
      · have z' : ¬ ((c % 10 ^ d : Nat) : Int) = 0 := by omega
        simp only [z, z', decide_true, decide_false, Bool.not_true, Bool.not_false, ne_eq, not_false_eq_true]

theorem fit_spec (s : Int) (X : Nat) (e : Int) :
    Elixir.Decimal.RangeLawsTest.«fit/1» (.tuple #[.integer s, .integer X, .integer e]) =
      .ok (.tuple #[fitV s X e, atoms (fitF s X e)]) := by
  rw [Elixir.Decimal.RangeLawsTest.«fit/1».eq_def]
  by_cases X0 : X = 0
  · subst X0
    simp only [fitV, fitF, ite_true, Int.natCast_zero, Int.ofNat_zero, cmp_gt, cmp_lt, Lynx.Except.ok_bind]
    by_cases h1 : 6144 < e
    · simp [h1]
    · by_cases h2 : e < -6176
      · simp [h1, h2]
      · simp [h1, h2]
  · split
    · rename_i h; simp at h; omega
    · rename_i heq
      simp only [Term.tuple.injEq, List.toArray, Array.mk.injEq, List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl, -⟩ := heq
      simp only [fit_digits, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
        cmp_lt]
      by_cases sub : e + ndig X - 1 < -6143
      · have hdrop : max (-6176 - e) 0 = ((tinyDrop e : Nat) : Int) := by unfold tinyDrop; omega
        simp only [sub, decide_true, boolT_true, max_int, hdrop, fit_round_off, cmp_eq, fit_inexact,
          guard_bool_ne, cmp_gt, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»]
        simp only [fitV, fitF, X0, sub, ite_false, ite_true, atoms, List.map_cons, List.map_nil]
        by_cases k0 : rq X (tinyDrop e) = 0
        · have k0' : ((rq X (tinyDrop e) : Nat) : Int) = 0 := by omega
          simp only [k0', decide_true, boolT_true, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
          simp only [k0, ite_true]
          rfl
        · have k0' : ¬ ((rq X (tinyDrop e) : Nat) : Int) = 0 := by omega
          simp only [k0', decide_false, boolT_false, k0, ite_false]
          by_cases ix : X % 10 ^ tinyDrop e = 0
          · simp only [ix, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
            by_cases d0 : 0 < tinyDrop e
            · have d0' : (0 : Int) < tinyDrop e := by omega
              simp only [d0, d0', decide_true, boolT_true, ite_true, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
              rfl
            · have d0' : ¬ (0 : Int) < tinyDrop e := by omega
              simp only [d0, d0', decide_false, boolT_false, ite_false, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
              rfl
          · simp only [ix, ne_eq, not_false_eq_true, decide_true, ite_true, Lynx.Except.pure_eq_ok,
              Lynx.Except.ok_bind]
            rfl
      · have hdrop : max ((ndig X : Int) - 34) 0 = ((ndig X - 34 : Nat) : Int) := by omega
        simp only [sub, decide_false, boolT_false, fit_rounded, Lynx.Except.ok_bind, max_int, hdrop, fit_inexact,
          guard_bool_ne, cmp_gt, fit_digits, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», rndF_sign]
        simp only [fitV, fitF, X0, sub, ite_false, atoms, decA, rndF_sign]
        have e0 : ((0 : Int) < ((ndig X - 34 : Nat) : Int)) ↔ 34 < ndig X := by omega
        have eov : (6144 < (rndF s X e).2.2 + ndig (rndF s X e).2.1 - 1) ↔ overF s X e := Iff.rfl
        simp only [e0, eov]
        by_cases ix : X % 10 ^ (ndig X - 34) = 0 <;> by_cases d0 : 34 < ndig X <;> by_cases ov : overF s X e <;>
          simp only [ix, d0, ov, ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
            Bool.false_eq_true, ite_false, ite_true, boolT_true, boolT_false, Lynx.Except.pure_eq_ok,
            Lynx.Except.ok_bind] <;>
          rfl
    · rename_i h; exact absurd rfl (h _ _ _)

end DecimalLaws
