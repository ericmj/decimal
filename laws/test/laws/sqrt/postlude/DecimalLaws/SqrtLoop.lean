module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common

@[expose] public section

open Lynx

/-!
`sqrt_loop/2`, the Babylonian iteration, returns `Nat.sqrt n` from any guess
at or above it: each step from above the root stays at or above it and goes
down, and a guess at most `n / guess` is the root.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem sqrt_le_of_sq {n g : Nat} (h : g * g ≤ n) : g ≤ Nat.sqrt n := by
  have hs := Nat.lt_succ_sqrt n
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_not_le
  intro hg
  have := Nat.mul_le_mul hg hg
  omega

theorem sqrt_lt_of_lt_sq {n g : Nat} (h : n < g * g) : Nat.sqrt n < g := by
  have hs := Nat.sqrt_le n
  apply Nat.lt_of_not_le
  intro hg
  have := Nat.mul_le_mul hg hg
  omega

/-- A step of the iteration from above the root stays at or above it. -/
theorem sqrt_step_ge (n g : Nat) (hlt : n / g < g) : Nat.sqrt n ≤ (g + n / g) / 2 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (by intro h; subst h; simp at hlt)
  have hq : n < (n / g + 1) * g := by
    have := Nat.lt_div_mul_add (a := n) g0
    rw [Nat.add_mul, Nat.one_mul]; exact this
  have hr := Nat.sqrt_le n
  generalize n / g = q at *
  generalize Nat.sqrt n = R at *
  apply Nat.le_of_not_lt
  intro h
  have h3 : g + q + 1 ≤ 2 * R := by omega
  have a : 4 * ((q + 1) * g) ≤ (g + q + 1) * (g + q + 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, g = q + 1 + d := ⟨g - (q + 1), by omega⟩
    have := Nat.zero_le (d * d)
    grind
  have b : (g + q + 1) * (g + q + 1) ≤ (2 * R) * (2 * R) := Nat.mul_le_mul h3 h3
  have c : (2 * R) * (2 * R) = 4 * (R * R) := by grind
  omega

theorem sqrt_loop_spec (n : Nat) (hn : 1 ≤ n) (g : Nat) (hg : Nat.sqrt n ≤ g) :
    «sqrt_loop/2» (.integer n) (.integer g) = .ok (.integer (Nat.sqrt n)) := by
  induction g using Nat.strongRecOn with
  | _ g ih =>
    have r1 : 1 ≤ Nat.sqrt n := sqrt_le_of_sq (by omega)
    have g0 : (g : Int) ≠ 0 := by omega
    rw [«sqrt_loop/2».eq_def]
    simp only [Erlang.erlang.«div/2_nonneg» (n : Int) g (by omega) g0, Lynx.Except.ok_bind,
      Erlang.erlang.«=</2_integers»]
    have hq : ((n : Int) / (g : Int)) = ((n / g : Nat) : Int) := by simp
    rw [hq]
    by_cases le : g ≤ n / g
    · have hg2 : g * g ≤ n := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < g)).mp le
        exact this
      have := sqrt_le_of_sq hg2
      have e : g = Nat.sqrt n := by omega
      simp only [show ((g : Int) ≤ ((n / g : Nat) : Int)) by omega, ite_true, Term.true]
      rw [← e]; rfl
    · simp only [show ¬((g : Int) ≤ ((n / g : Nat) : Int)) by omega, ite_false, Term.false,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind]
      have hs : Erlang.erlang.«bsr/2» (.integer ((g : Int) + ((n / g : Nat) : Int))) (.integer 1) =
          .ok (.integer (((g + n / g) / 2 : Nat) : Int)) := by
        simp only [Erlang.erlang.«bsr/2», Int.shiftRight_eq_div_pow]
        congr 2
      rw [hs, Lynx.Except.ok_bind]
      have step := sqrt_step_ge n g (by omega)
      exact ih _ (by omega) step

end DecimalLaws
