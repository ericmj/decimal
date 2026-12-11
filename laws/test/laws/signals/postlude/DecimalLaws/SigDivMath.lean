module

public import Lynx
public import DecimalLaws.SigDivCode
public import DecimalLaws.SigDivSpec
public import DecimalLaws.SigWith

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The flags `div/2` records are those `expected_div_flags/2` lists, once sorted
(`divFl_sorted`). The aligned dividend `a` and divisor `b` of `div_adjust/2`
are `A` and `B` scaled by powers of ten, so the law's quotient of `A` scaled
by `10 ^ divScale` is the code's 35-digit quotient `N` of `a * 10 ^ 34` by `b`
followed by `t` more digits, which are zero exactly when the code's remainder
is (`div_link`). A digit past the 34th of the law's quotient is nonzero when
the code's remainder or the last digit of `N` is, and the law's 34-digit
exponent is above `exp(x) - exp(y)` when the code's adjust is negative or
zero, which is when it keeps all 35 digits of an exact quotient.
-/

namespace DecimalLaws

/-- The law's scaled quotient is the code's quotient followed by `t` digits. -/
theorem div_link (A B : Nat) (hA : 0 < A) (hB : 0 < B) :
    ∃ t : Nat, (divScale 34 A B : Int) = (divAdjP A B).2.2 + 34 + t ∧
      A * 10 ^ divScale 34 A B / B = (divAdjP A B).1 * 10 ^ 34 / (divAdjP A B).2.1 * 10 ^ t +
        (divAdjP A B).1 * 10 ^ 34 % (divAdjP A B).2.1 * 10 ^ t / (divAdjP A B).2.1 ∧
      (A * 10 ^ divScale 34 A B % B = 0 ↔
        (divAdjP A B).1 * 10 ^ 34 % (divAdjP A B).2.1 * 10 ^ t % (divAdjP A B).2.1 = 0) := by
  obtain ⟨k1, k2, ha, hb, hadj, -, -⟩ := divAdjP_props A B hA hB
  have hle := divAdjP_adj_le A B
  have hS : (34 : Int) + ndig B - ndig A + 2 ≤ divScale 34 A B := by unfold divScale; omega
  obtain ⟨t, ht⟩ : ∃ t : Nat, (t : Int) = divScale 34 A B - (divAdjP A B).2.2 - 34 :=
    ⟨(divScale 34 A B - (divAdjP A B).2.2 - 34).toNat, by omega⟩
  refine ⟨t, by omega, ?_⟩
  generalize divScale 34 A B = S at *
  rw [ha, hb]
  rw [hadj] at ht
  have hexp : S + k2 = k1 + 34 + t := by omega
  have pk : 0 < 10 ^ k2 := pow10_posA k2
  have key : A * 10 ^ S * 10 ^ k2 = A * 10 ^ k1 * 10 ^ 34 * 10 ^ t :=
    calc A * 10 ^ S * 10 ^ k2 = A * 10 ^ (S + k2) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = A * 10 ^ (k1 + 34 + t) := by rw [hexp]
      _ = A * 10 ^ k1 * 10 ^ 34 * 10 ^ t := by rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hQ : A * 10 ^ S / B = A * 10 ^ S * 10 ^ k2 / (B * 10 ^ k2) := (Nat.mul_div_mul_right _ _ pk).symm
  have hR : (A * 10 ^ S % B = 0 ↔ A * 10 ^ S * 10 ^ k2 % (B * 10 ^ k2) = 0) := by
    rw [Nat.mul_mod_mul_right]
    constructor
    · intro h; rw [h, Nat.zero_mul]
    · intro h
      rcases Nat.mul_eq_zero.mp h with h | h
      · exact h
      · omega
  have hB' : 0 < B * 10 ^ k2 := Nat.mul_pos hB pk
  rw [hQ, hR, key]
  generalize A * 10 ^ k1 * 10 ^ 34 = X
  generalize B * 10 ^ k2 = b at hB' ⊢
  have hX : X * 10 ^ t = X % b * 10 ^ t + X / b * 10 ^ t * b := by
    have h := Nat.div_add_mod X b
    calc X * 10 ^ t = (b * (X / b) + X % b) * 10 ^ t := by rw [h]
      _ = X % b * 10 ^ t + X / b * 10 ^ t * b := by
        rw [Nat.add_mul, Nat.add_comm]
        congr 1
        rw [Nat.mul_comm b, Nat.mul_assoc, Nat.mul_comm b, ← Nat.mul_assoc]
  rw [hX, Nat.add_mul_div_right _ _ hB', Nat.add_mul_mod_self_right, Nat.add_comm]
  exact ⟨rfl, Iff.rfl⟩

theorem sort_rounded_inexact :
    Erlang.lists.«sort/1» (atoms ["rounded", "inexact"]) = .ok (atoms ["inexact", "rounded"]) := by
  show Erlang.lists.«sort/1» (.cons (.atom "rounded") (.cons (.atom "inexact") .nil)) = _
  rw [Erlang.lists.«sort/1»]; rfl

theorem sort_inexact_rounded :
    Erlang.lists.«sort/1» (atoms ["inexact", "rounded"]) = .ok (atoms ["inexact", "rounded"]) := by
  show Erlang.lists.«sort/1» (.cons (.atom "inexact") (.cons (.atom "rounded") .nil)) = _
  rw [Erlang.lists.«sort/1»]; rfl

theorem sort_nil : Erlang.lists.«sort/1» (atoms []) = .ok (atoms []) := by
  show Erlang.lists.«sort/1» .nil = _
  rw [Erlang.lists.«sort/1»]; rfl

/-- The flags of a 35-digit coefficient are those of its last digit. -/
theorem flagsC_35 (N : Nat) (hN : ndig N = 34 + 1) : flagsC N false = lostSig (decide (N % 10 ≠ 0)) := by
  unfold flagsC
  rw [hN, ite_eq_left_of_eq_true _ _ (by simp)]
  show lostSig (decide (N % 10 ^ 1 ≠ 0)) = _
  rw [Nat.pow_one]

/-- The last digits of `N` followed by `t` digits `q`. -/
theorem mod_tail (N t q : Nat) (hq : q < 10 ^ t) : (N * 10 ^ t + q) % 10 ^ (t + 1) = N % 10 * 10 ^ t + q := by
  have h1 : N * 10 ^ t = N / 10 * 10 ^ (t + 1) + N % 10 * 10 ^ t := by
    have h := Nat.div_add_mod N 10
    calc N * 10 ^ t = (10 * (N / 10) + N % 10) * 10 ^ t := by rw [h]
      _ = N / 10 * 10 ^ (t + 1) + N % 10 * 10 ^ t := by
        rw [Nat.add_mul, Nat.pow_succ]
        congr 1
        rw [Nat.mul_comm 10 (N / 10), Nat.mul_assoc, Nat.mul_comm 10 (10 ^ t)]
  have hm : N % 10 * 10 ^ t ≤ 9 * 10 ^ t := Nat.mul_le_mul_right _ (by omega)
  have hp : 10 ^ (t + 1) = 10 * 10 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h1, Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  generalize N % 10 * 10 ^ t = u at *
  generalize 10 ^ (t + 1) = w at *
  generalize 10 ^ t = p at *
  omega

/-- The law's quotient has the adjusted exponent of the code's: its digits
past the 35th are the `t` its scale has past the code's. -/
theorem div_adjusted (A B : Nat) (hA : 0 < A) (hB : 0 < B) :
    (ndig (A * 10 ^ divScale 34 A B / B) : Int) - divScale 34 A B = 1 - (divAdjP A B).2.2 := by
  obtain ⟨t, hS, hQ, -⟩ := div_link A B hA hB
  obtain ⟨k1, k2, -, hb, -, hba, hab⟩ := divAdjP_props A B hA hB
  have bpos : 0 < (divAdjP A B).2.1 := by rw [hb]; exact Nat.mul_pos hB (pow10_posA k2)
  have nd := quot_digitsP _ _ 34 bpos hba hab
  rw [hQ, hS]
  generalize 10 ^ 34 = T at *
  generalize (divAdjP A B).1 * T = X at *
  generalize (divAdjP A B).2.1 = b at *
  have hr : X % b < b := Nat.mod_lt _ bpos
  have Npos : 1 ≤ X / b := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, ndig_zero] at nd
    omega
  have hq : X % b * 10 ^ t / b < 10 ^ t := by
    rw [Nat.div_lt_iff_lt_mul bpos, Nat.mul_comm (X % b)]
    exact Nat.mul_lt_mul_of_pos_left hr (pow10_posA t)
  rw [ndig_tailA _ t _ Npos hq, nd]
  push_cast
  omega

theorem divFl_sorted (A B : Nat) (hA : 0 < A) (hB : 0 < B) :
    Erlang.lists.«sort/1» (atoms (divFl A B)) = .ok (atoms (expDF A B)) := by
  obtain ⟨t, hS, hQ, hR⟩ := div_link A B hA hB
  obtain ⟨k1, k2, -, hb, -, hba, hab⟩ := divAdjP_props A B hA hB
  have bpos : 0 < (divAdjP A B).2.1 := by rw [hb]; exact Nat.mul_pos hB (pow10_posA k2)
  have nd := quot_digitsP _ _ 34 bpos hba hab
  unfold divFl expDF
  rw [hQ]
  generalize 10 ^ 34 = T at *
  simp only [ne_eq, hR]
  generalize divScale 34 A B = S at *
  generalize (divAdjP A B).1 * T = X at *
  generalize (divAdjP A B).2.1 = b at *
  generalize (divAdjP A B).2.2 = adj at *
  have hr : X % b < b := Nat.mod_lt _ bpos
  have Npos : 1 ≤ X / b := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, ndig_zero] at nd
    omega
  generalize X / b = N at *
  generalize X % b = r at *
  have hq : r * 10 ^ t / b < 10 ^ t := by
    rw [Nat.div_lt_iff_lt_mul bpos, Nat.mul_comm r]
    exact Nat.mul_lt_mul_of_pos_left hr (pow10_posA t)
  have hqr : r * 10 ^ t = b * (r * 10 ^ t / b) + r * 10 ^ t % b := (Nat.div_add_mod _ _).symm
  generalize hqd : r * 10 ^ t / b = q at *
  rw [ndig_tailA N t q Npos hq, nd, show 34 + 1 + t - 34 = t + 1 by omega, mod_tail N t q hq]
  have f35 := flagsC_35 N nd
  by_cases r0 : r = 0
  · subst r0
    have q0 : q = 0 := by rw [← hqd, Nat.zero_mul, Nat.zero_div]
    subst q0
    simp only [Nat.zero_mul, Nat.zero_mod, ne_eq, not_true_eq_false, ite_false, false_or, Nat.add_zero]
    by_cases n10 : N % 10 = 0
    · have z : N % 10 * 10 ^ t = 0 := by rw [n10, Nat.zero_mul]
      simp only [z, not_true_eq_false, ite_false]
      rw [f35, n10]
      by_cases neg : adj + 34 < 0
      · have g : S < t + 1 := by omega
        simp only [neg, g, ite_true, decide_not, decide_true, Bool.not_true, lostSig]
        exact sort_one "rounded"
      · simp only [neg, ite_false]
        obtain ⟨k0, hk0, hk0e, hst, spos⟩ := strip_spec N 0 (by omega)
        have k1' : 1 ≤ k0 := by
          by_cases k00 : k0 = 0
          · subst k00; rw [Nat.pow_zero, Nat.mul_one] at hk0; rw [← hk0] at hst; omega
          · omega
        unfold stripKP
        rw [hk0e, show ((34 : Nat) : Int) = 34 from rfl]
        generalize (strip N 0).1 = st at *
        by_cases z0 : adj + 34 = 0
        · have g : S < t + 1 := by omega
          have hj : ((0 : Int) + k0 - min ((0 : Int) + k0) (adj + 34)).toNat = k0 := by omega
          rw [hj, ← hk0, f35, n10]
          simp only [g, ite_true, decide_not, decide_true, Bool.not_true, lostSig]
          exact sort_one "rounded"
        · have g : ¬ S < t + 1 := by omega
          obtain ⟨j, hj⟩ : ∃ j : Nat, ((0 : Int) + k0 - min ((0 : Int) + k0) (adj + 34)).toNat = j := ⟨_, rfl⟩
          have hjk : j < k0 := by omega
          rw [hj]
          have small : ¬ 34 < ndig (st * 10 ^ j) := by
            have m1 := ndig_mul st j spos
            have m2 := ndig_mul st k0 spos
            rw [← hk0, nd] at m2
            omega
          simp only [flagsC, small, g, ite_false]
          exact sort_nil
    · have z : ¬ N % 10 * 10 ^ t = 0 := by
        intro h
        rcases Nat.mul_eq_zero.mp h with h | h
        · exact n10 h
        · exact absurd h (by simp)
      simp only [z, not_false_eq_true, ite_true]
      have flN : flagsC N false = ["inexact", "rounded"] := by
        rw [f35]; simp [n10, lostSig]
      by_cases neg : adj + 34 < 0
      · simp only [neg, ite_true, flN]
        exact sort_inexact_rounded
      · simp only [neg, ite_false]
        obtain ⟨k0, hk0, hk0e, hst, spos⟩ := strip_spec N 0 (by omega)
        have k00 : k0 = 0 := by
          by_cases k0z : k0 = 0
          · exact k0z
          · exfalso; apply n10
            rw [hk0]
            obtain ⟨k', rfl⟩ : ∃ k', k0 = k' + 1 := ⟨k0 - 1, by omega⟩
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
        subst k00
        unfold stripKP
        rw [hk0e, show ((34 : Nat) : Int) = 34 from rfl]
        have hj : ((0 : Int) + ((0 : Nat) : Int) - min ((0 : Int) + ((0 : Nat) : Int)) (adj + 34)).toNat = 0 := by
          omega
        rw [hj, Nat.pow_zero, Nat.mul_one]
        rw [Nat.pow_zero, Nat.mul_one] at hk0
        rw [← hk0, flN]
        exact sort_inexact_rounded
  · have cond : (¬ r * 10 ^ t % b = 0 ∨ ¬ N % 10 * 10 ^ t + q = 0) := by
      by_cases h1 : r * 10 ^ t % b = 0
      · right
        intro h2
        have q0 : q = 0 := by omega
        rw [h1, q0, Nat.mul_zero, Nat.add_zero] at hqr
        rcases Nat.mul_eq_zero.mp hqr with h | h
        · exact r0 h
        · exact absurd h (by simp)
      · left; exact h1
    simp only [r0, ne_eq, not_false_eq_true, ite_true, cond]
    exact sort_rounded_inexact

end DecimalLaws
