module

public import DecimalLaws.Terms
public import Elixir.Decimal

@[expose] public section

open Lynx

/-!
The powers of ten and digit counts of `Decimal`. `pow10/1` answers from a table
up to `10^104` and squares above it; `coef_length/1` counts digits with a ladder
of literal comparisons below `10^18` and above it with
`integer_decimal_digit_count/2`, which corrects an estimate from the bit length
one digit at a time. On a positive coefficient it returns `L` with
`10^(L-1) ≤ coef < 10^L`.
-/

namespace DecimalLaws

open Elixir.Decimal

meta section
open Lean Elab Tactic in
/-- Case on the first `tb` condition in the goal of a pure computation. -/
elab "tb_split" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := tgt.find? (·.isAppOfArity ``DecimalLaws.tb 2) | throwError "no tb left"
  let stx ← Lean.Elab.Term.exprToSyntax (e.getArg! 0)
  evalTactic (← `(tactic| by_cases htb : $stx <;>
    simp only [DecimalLaws.tb_of_pos, DecimalLaws.tb_of_neg, htb, not_false_eq_true,
      DecimalLaws.eguard_true, DecimalLaws.eguard_false, Lynx.Except.andAlso_true,
      Lynx.Except.andAlso_false]))
end

set_option maxRecDepth 10000 in
theorem pow10_small (n : Nat) (h : n ≤ 104) : «pow10/1» (.integer n) = .ok (.integer (10 ^ n)) := by
  rw [«pow10/1».eq_def]
  repeat (rcases n with _ | n; · rfl)
  omega

theorem pow10_code (n : Nat) : «pow10/1» (.integer n) = .ok (.integer ((10 : Int) ^ n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  by_cases small : n ≤ 104
  · exact pow10_small n small
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 105 := ⟨n - 105, by omega⟩
  rw [«pow10/1».eq_def]
  simp only
  have half := ih ((k + 105) / 2) (by omega)
  simp only [gt_int, guard_tb, show (104 : Int) < ((k + 105 : Nat) : Int) by omega, ite_true]
  simp only [Erlang.erlang.«bsr/2», Lynx.Except.ok_bind]
  rw [← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, half]
  have band : Erlang.erlang.«band/2» (Term.integer ((k + 105 : Nat) : Int)) (Term.integer 1) =
      .ok (.integer (((k + 105) % 2 : Nat) : Int)) := by
    show Except.ok (Term.integer (Int.ofNat ((k + 105) &&& 1))) = _
    rw [Nat.and_one_is_mod]; rfl
  simp only [mul_int, band, Lynx.Except.ok_bind, eq_int]
  have split : 10 ^ (k + 105) =
      (10 : Int) ^ ((k + 105) / 2) * 10 ^ ((k + 105) / 2) * 10 ^ ((k + 105) % 2) := by
    rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
  rw [split]
  rcases Nat.mod_two_eq_zero_or_one (k + 105) with h | h <;> simp [h, tb]

theorem pow10_nat (n : Nat) : «pow10/1» (.integer n) = .ok (.integer ((10 ^ n : Nat) : Int)) := by
  rw [pow10_code, Int.natCast_pow]; rfl

theorem bit_length_pos (c : Nat) : ∃ b : Int, 1 ≤ b ∧ «bit_length/1» (.integer c) = .ok (.integer b) := by
  obtain ⟨bytes, ne, enc, -⟩ := Erlang.binary.encode_unsigned_bytes c
  cases bytes with
  | nil => exact absurd rfl ne
  | cons b bs =>
  simp only [«bit_length/1», enc, Lynx.Except.ok_bind, Term.Bitstring.matchInteger_byte,
    Term.Bitstring.extract_some]
  simp only [Term.Bitstring.matchTail, Erlang.erlang.«bit_size/1», Nat.mod_one, ge_int, guard_tb]
  simp only [show (1 ≤ 1 ∧ 1 ≤ 256) = True by decide, ite_true, beq_self_eq_true]
  (repeat' split) <;> simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, add_int] <;>
    exact ⟨_, by omega, rfl⟩

/-- One step of `integer_decimal_digit_count/2`. -/
theorem idc2_eq (c d : Nat) (hd : 1 ≤ d) :
    «integer_decimal_digit_count/2» (.integer c) (.integer d) =
      if 10 ^ d ≤ c then «integer_decimal_digit_count/2» (.integer c) (.integer (d + 1 : Nat))
      else if 1 < d ∧ c < 10 ^ (d - 1) then
        «integer_decimal_digit_count/2» (.integer c) (.integer (d - 1 : Nat))
      else .ok (.integer d) := by
  rw [«integer_decimal_digit_count/2».eq_def]
  simp only [pow10_nat, Lynx.Except.ok_bind, ge_int, gt_int, sub_int, add_int]
  rw [show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega]
  simp only [pow10_nat, lt_int, Lynx.Except.ok_bind]
  by_cases h1 : 10 ^ d ≤ c
  · simp only [h1, ite_true, tb_of_pos (show ((10 ^ d : Nat) : Int) ≤ c by omega)]
    rfl
  · simp only [h1, ite_false, tb_of_neg (show ¬((10 ^ d : Nat) : Int) ≤ c by omega)]
    by_cases h2 : 1 < d
    · simp only [Lynx.Except.ok_bind, tb_of_pos (show (1 : Int) < d by omega), Except.andAlso_true]
      by_cases h3 : c < 10 ^ (d - 1)
      · simp only [h2, h3, and_self, ite_true,
          tb_of_pos (show (c : Int) < ((10 ^ (d - 1) : Nat) : Int) by omega)]
      · simp only [Lynx.Except.pure_eq_ok, h3, and_false, ite_false,
          tb_of_neg (show ¬(c : Int) < ((10 ^ (d - 1) : Nat) : Int) by omega)]
    · simp only [Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, h2, false_and, ite_false,
        tb_of_neg (show ¬(1 : Int) < d by omega), Except.andAlso_false]

/-- Once the estimate is at most the digit count, the loop only counts up. -/
theorem idc2_up (c : Nat) : ∀ n d : Nat, c - d ≤ n → 1 ≤ d → 10 ^ (d - 1) ≤ c →
    ∃ L : Nat, «integer_decimal_digit_count/2» (.integer c) (.integer d) = .ok (.integer L) ∧
      DigitsOf c L := by
  intro n
  induction n with
  | zero =>
    intro d hn hd hp
    have : d < 10 ^ d := Nat.lt_pow_self (by omega)
    rw [idc2_eq c d hd, ifn (by omega), ifn (by omega)]
    exact ⟨d, rfl, hp, by omega⟩
  | succ n ih =>
    intro d hn hd hp
    have : d < 10 ^ d := Nat.lt_pow_self (by omega)
    rw [idc2_eq c d hd]
    by_cases h1 : 10 ^ d ≤ c
    · simp only [h1, ↓reduceIte]
      exact ih (d + 1) (by omega) (by omega) (by simpa using h1)
    · rw [ifn h1, ifn (by omega)]
      exact ⟨d, rfl, hp, by omega⟩

theorem idc2_code (c : Nat) (hc : 1 ≤ c) : ∀ d : Nat, 1 ≤ d →
    ∃ L : Nat, «integer_decimal_digit_count/2» (.integer c) (.integer d) = .ok (.integer L) ∧
      DigitsOf c L := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro hd
  rw [idc2_eq c d hd]
  by_cases h1 : 10 ^ d ≤ c
  · simp only [h1, ↓reduceIte]
    exact idc2_up c _ _ (Nat.le_refl _) (by omega) (by simpa using h1)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 1 < d ∧ c < 10 ^ (d - 1)
    · simp only [h2]
      exact ih (d - 1) (by omega) (by omega)
    · simp only [h2]
      refine ⟨d, rfl, ?_, by omega⟩
      by_cases h3 : 1 < d
      · omega
      · obtain rfl : d = 1 := by omega
        simpa using hc

theorem idc1_code (c : Nat) (hc : 1 ≤ c) :
    ∃ L : Nat, «integer_decimal_digit_count/1» (.integer c) = .ok (.integer L) ∧ DigitsOf c L := by
  obtain ⟨b, hb, eq⟩ := bit_length_pos c
  simp only [«integer_decimal_digit_count/1», eq, Lynx.Except.ok_bind, sub_int, mul_int,
    Erlang.erlang.«div/2»]
  simp only [show (281474976710656 : Int) ≠ 0 by decide, ite_false, add_int, Lynx.Except.ok_bind]
  have nonneg : 0 ≤ ((b - 1) * 84732411018728).tdiv 281474976710656 :=
    Int.tdiv_nonneg (by omega) (by decide)
  obtain ⟨d, hd⟩ : ∃ d : Nat, ((b - 1) * 84732411018728).tdiv 281474976710656 + 1 = (d : Int) :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [hd]
  exact idc2_code c hc d (by omega)

theorem coef_length_code (c : Nat) (hc : 1 ≤ c) :
    ∃ L : Nat, «coef_length/1» (.integer c) = .ok (.integer L) ∧ DigitsOf c L := by
  simp only [«coef_length/1», lt_int, le_int, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]
  repeat' tb_split
  all_goals first
    | exact idc1_code c hc
    | exact ⟨_, rfl, by simp only [DigitsOf, Nat.reducePow, Nat.reduceSub]; omega⟩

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
