module

public import Lynx
public import Elixir.Decimal

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The digit counts and powers of ten `Decimal` computes. `ndig` is the number of
decimal digits of a natural number, `pow10/1` is `10 ^ n` for every natural
`n`, and `coef_length/1` is `ndig` for every natural coefficient: a ladder of
literal comparisons below `10 ^ 18`, and above it
`integer_decimal_digit_count/2`, which moves its estimate from the bit length
one digit at a time towards `ndig`.
-/

namespace DecimalLaws

/-- The number of decimal digits of a natural number, `1` for `0`. -/
def ndig (c : Nat) : Nat := if c < 10 then 1 else ndig (c / 10) + 1
termination_by c
decreasing_by omega

theorem ndig_pos (c : Nat) : 1 ≤ ndig c := by
  unfold ndig; split <;> omega

theorem one_le_pow10 (k : Nat) : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by omega)

theorem lt_pow_iff (c k : Nat) (pos : 1 ≤ c) : c < 10 ^ k ↔ ndig c ≤ k := by
  induction k generalizing c with
  | zero => have := ndig_pos c; simp; omega
  | succ k ih =>
    rw [Nat.pow_succ]
    unfold ndig
    by_cases small : c < 10
    · simp only [small, ite_true]
      have := Nat.mul_le_mul_right 10 (one_le_pow10 k)
      omega
    · simp only [small, ite_false]
      have := ih (c / 10) (by omega)
      have e : c / 10 < 10 ^ k ↔ c < 10 ^ k * 10 := Nat.div_lt_iff_lt_mul (by omega)
      omega

theorem ndig_lt (c : Nat) : c < 10 ^ ndig c := by
  by_cases c0 : c = 0
  · subst c0; exact Nat.lt_of_lt_of_le (by omega) (one_le_pow10 _)
  · exact (lt_pow_iff c (ndig c) (by omega)).mpr (Nat.le_refl _)

theorem ndig_le (c : Nat) (pos : 1 ≤ c) : 10 ^ (ndig c - 1) ≤ c := by
  have := lt_pow_iff c (ndig c - 1) pos
  have := ndig_pos c
  omega

theorem ndig_eq (c k : Nat) (pos : 1 ≤ c) (lo : 10 ^ (k - 1) ≤ c) (hi : c < 10 ^ k) : ndig c = k := by
  have h1 := (lt_pow_iff c k pos).mp hi
  have h2 := lt_pow_iff c (k - 1) pos
  have := ndig_pos c
  omega

theorem ndig_le_of_lt (c d : Nat) (one : 1 ≤ d) (h : c < 10 ^ d) : ndig c ≤ d := by
  by_cases c0 : c = 0
  · subst c0; unfold ndig; simp; omega
  · exact (lt_pow_iff c d (by omega)).mp h

theorem ndig_mul (c k : Nat) (pos : 1 ≤ c) : ndig (c * 10 ^ k) = ndig c + k := by
  have lo := ndig_le c pos
  have hi := ndig_lt c
  have one := ndig_pos c
  have pk : 0 < 10 ^ k := Nat.pos_of_ne_zero (by simp)
  apply ndig_eq
  · exact Nat.le_trans pos (Nat.le_mul_of_pos_right _ pk)
  · have : ndig c + k - 1 = (ndig c - 1) + k := by omega
    rw [this, Nat.pow_add]
    exact Nat.mul_le_mul_right _ lo
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hi pk

open Elixir.Decimal

def chkInt (r : Except Exception Term) (v : Int) : Bool :=
  match r with
  | .ok (.integer w) => w == v
  | _ => false

theorem chkInt_eq {r : Except Exception Term} {v : Int} (h : chkInt r v = true) :
    r = .ok (.integer v) := by
  unfold chkInt at h
  split at h
  · simp at h; subst h; rfl
  · simp at h

theorem pow10_small (n : Nat) (h : n < 105) :
    «pow10/1» (.integer n) = .ok (.integer (10 ^ n)) := by
  rw [«pow10/1».eq_def]
  apply chkInt_eq
  revert n
  decide +kernel


theorem band_one (n : Nat) : Erlang.erlang.«band/2» (.integer n) (.integer 1) = .ok (.integer (n % 2 : Nat)) := by
  have := Erlang.erlang.«band/2_mask» (n : Int) 1 (by omega)
  simp at this
  rw [this]; simp

theorem bsr_one (n : Nat) : Erlang.erlang.«bsr/2» (.integer n) (.integer 1) = .ok (.integer (n / 2 : Nat)) := by
  simp [Erlang.erlang.«bsr/2», Int.shiftRight_eq_div_pow]

theorem pow10_nat (n : Nat) : «pow10/1» (.integer n) = .ok (.integer (10 ^ n)) := by
  by_cases small : n < 105
  · exact pow10_small n small
  · have ih := pow10_nat (n / 2)
    rw [«pow10/1».eq_def]
    repeat (split <;> (try (rename_i h; simp at h; omega)))
    simp only [Except.guard, Erlang.erlang.«>/2_integers»]
    have hb : (104:Int) < n := by omega
    have ih' : «pow10/1» (.integer ((n:Int)/2)) = .ok (.integer (10 ^ (n / 2))) := by
      rw [show ((n:Int)/2) = ((n/2 : Nat) : Int) by omega]; exact ih
    simp [hb, bsr_one, band_one, ih']
    by_cases odd : (n:Int) % 2 = 1
    · have e : n = n / 2 + n / 2 + 1 := by omega
      simp only [odd, ite_true]
      simp
      conv => rhs; rw [e]
      rw [Int.pow_succ, Int.pow_add]
    · have e : n = n / 2 + n / 2 := by omega
      simp only [odd, ite_false]
      conv => rhs; rw [e]
      rw [Int.pow_add]
termination_by n
decreasing_by omega


theorem pow10_int (n : Int) (h : 0 ≤ n) : «pow10/1» (.integer n) = .ok (.integer (10 ^ n.toNat)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  simpa using pow10_nat m

theorem idc2 (c : Nat) (pos : 1 ≤ c) (d : Nat) :
    «integer_decimal_digit_count/2» (.integer c) (.integer d) = .ok (.integer (ndig c)) := by
  rw [«integer_decimal_digit_count/2».eq_def]
  simp only [pow10_nat, bind, Except.bind, Erlang.erlang.«>=/2_integers»]
  have hlt := ndig_lt c
  have hle := ndig_le c pos
  have hd := lt_pow_iff c d pos
  have hp : ((10:Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
  by_cases up : (10:Int) ^ d ≤ c
  · have : d < ndig c := by omega
    have ih := idc2 c pos (d + 1)
    simp only [up, ite_true, Term.true, Erlang.erlang.«+/2_integers»]
    simpa using ih
  · simp only [up, ite_false, Term.false]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have : d ≠ 0 := (by intro h; subst h; simp at up; omega); omega⟩
    have hm := lt_pow_iff c m pos
    have hpm : ((10:Int) ^ m) = ((10 ^ m : Nat) : Int) := by simp
    simp only [Erlang.erlang.«-/2_integers», Erlang.erlang.«>/2_integers», Int.natCast_add, Int.natCast_one,
      Int.add_sub_cancel, pow10_nat, Erlang.erlang.«</2_integers»]
    by_cases down : 1 < m + 1 ∧ c < 10 ^ m
    · have : ndig c < m + 1 := by omega
      have ih := idc2 c pos m
      simp [show (1:Int) < m + 1 by omega, show (c:Int) < 10 ^ m by omega, ih]
    · have : ndig c = m + 1 := by have := ndig_pos c; omega
      rw [this]
      by_cases m0 : 1 < m + 1
      · simp [show (1:Int) < m + 1 by omega, show ¬ (c:Int) < 10 ^ m by omega]
      · simp [show ¬ (1:Int) < m + 1 by omega]
termination_by (ndig c - d) + (d - ndig c)
decreasing_by all_goals omega


theorem bit_length_pos (c : Nat) : ∃ b : Int, 1 ≤ b ∧ «bit_length/1» (.integer c) = .ok (.integer b) := by
  obtain ⟨bytes, ne, enc, _⟩ := Erlang.binary.encode_unsigned_bytes c
  obtain ⟨b0, bs, rfl⟩ : ∃ b0 bs, bytes = b0 :: bs := by
    cases bytes with
    | nil => exact absurd rfl ne
    | cons b0 bs => exact ⟨b0, bs, rfl⟩
  rw [«bit_length/1»]
  simp only [enc, bind, Except.bind]
  rw [Term.Bitstring.matchInteger_byte]
  simp only [Term.Bitstring.extract_some, Term.Bitstring.matchTail, Nat.mod_one]
  simp only [show (1 ≤ 1 ∧ 1 ≤ 256) by omega, ite_true, beq_self_eq_true, Erlang.erlang.«bit_size/1»]
  generalize Term.Bitstring.bitSize _ _ = n
  simp only [Lynx.Except.guard_eq, Erlang.erlang.«>=/2_integers», Lynx.Except.tryWith_ok]
  generalize (b0.toNat : Int) = b
  by_cases h128 : (128:Int) ≤ b
  · simp [*]; first | omega | (refine ⟨_, ?_, rfl⟩; omega)
  by_cases h64 : (64:Int) ≤ b
  · simp [*]; first | omega | (refine ⟨_, ?_, rfl⟩; omega)
  by_cases h32 : (32:Int) ≤ b
  · simp [*]; first | omega | (refine ⟨_, ?_, rfl⟩; omega)
  by_cases h16 : (16:Int) ≤ b
  · simp [*]; first | omega | (refine ⟨_, ?_, rfl⟩; omega)
  by_cases h8 : (8:Int) ≤ b
  · simp [*]; first | omega | (refine ⟨_, ?_, rfl⟩; omega)
  by_cases h4 : (4:Int) ≤ b
  · simp [*]; first | omega | (refine ⟨_, ?_, rfl⟩; omega)
  by_cases h2 : (2:Int) ≤ b
  · simp [*]; first | omega | (refine ⟨_, ?_, rfl⟩; omega)
  simp [*]; first | omega | (refine ⟨_, ?_, rfl⟩; omega)


theorem idc1 (c : Nat) (pos : 1 ≤ c) :
    «integer_decimal_digit_count/1» (.integer c) = .ok (.integer (ndig c)) := by
  obtain ⟨b, hb, bl⟩ := bit_length_pos c
  rw [«integer_decimal_digit_count/1»]
  have nn : 0 ≤ (b - 1) * 84732411018728 := Int.mul_nonneg (by omega) (by omega)
  simp only [bl, bind, Except.bind, Erlang.erlang.«-/2_integers», Erlang.erlang.«*/2_integers»,
]
  rw [Erlang.erlang.«div/2_nonneg» _ _ nn (by decide)]
  have q0 : 0 ≤ (b - 1) * 84732411018728 / 281474976710656 := Int.ediv_nonneg nn (by decide)
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le q0
  rw [hq]
  simp only [Erlang.erlang.«+/2_integers»]
  have := idc2 c pos (q + 1)
  simpa using this

theorem lt_t {x y : Int} (h : x < y) : Erlang.erlang.«</2» (.integer x) (.integer y) = .ok Term.true := by
  simp [h]
theorem lt_f {x y : Int} (h : ¬ x < y) : Erlang.erlang.«</2» (.integer x) (.integer y) = .ok Term.false := by
  simp [h]
theorem le_t {x y : Int} (h : x ≤ y) : Erlang.erlang.«=</2» (.integer x) (.integer y) = .ok Term.true := by
  simp [h]
theorem le_f {x y : Int} (h : ¬ x ≤ y) : Erlang.erlang.«=</2» (.integer x) (.integer y) = .ok Term.false := by
  simp [h]
theorem coef_length_nat (c : Nat) : «coef_length/1» (.integer c) = .ok (.integer (ndig c)) := by
  by_cases c0 : c = 0
  · subst c0; rw [«coef_length/1»]; simp [ndig]
  rw [«coef_length/1»]
  by_cases g1 : (c:Int) < 1000000000
  all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
  · skip
    by_cases r1 : (c:Int) < 10
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 1 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r2 : (c:Int) < 100
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 2 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r3 : (c:Int) < 1000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 3 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r4 : (c:Int) < 10000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 4 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r5 : (c:Int) < 100000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 5 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r6 : (c:Int) < 1000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 6 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r7 : (c:Int) < 10000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 7 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r8 : (c:Int) < 100000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 8 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    rw [ndig_eq c 9 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
  by_cases g2 : (c:Int) ≤ 576460752303423487
  all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
  · skip
    by_cases r10 : (c:Int) < 10000000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 10 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r11 : (c:Int) < 100000000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 11 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r12 : (c:Int) < 1000000000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 12 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r13 : (c:Int) < 10000000000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 13 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r14 : (c:Int) < 100000000000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 14 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r15 : (c:Int) < 1000000000000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 15 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r16 : (c:Int) < 10000000000000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 16 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    by_cases r17 : (c:Int) < 100000000000000000
    all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
    · rw [ndig_eq c 17 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
    rw [ndig_eq c 18 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
  by_cases g3 : (c:Int) < 1000000000000000000
  all_goals simp (disch := omega) only [lt_t, lt_f, le_t, le_f, Lynx.Except.guard_ok, Term.true, Term.false, bind, Except.bind, pure]
  · rw [ndig_eq c 18 (by omega) (by simp only [Nat.reduceSub, Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]; rfl
  simp only [idc1 c (by omega)]
  rfl

end DecimalLaws
