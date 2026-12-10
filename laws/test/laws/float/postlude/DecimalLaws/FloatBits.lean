module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.Digits
public import DecimalLaws.FloatBase

@[expose] public section

open Lynx

namespace DecimalLaws

theorem bl_unsigned : ∀ (fuel n : Nat), 1 ≤ n → n < fuel →
    ∃ (b0 : UInt8) (rest : List UInt8), (Lynx.Binary.unsignedBytes fuel n).reverse = b0 :: rest ∧
      1 ≤ b0.toNat ∧ b0.toNat * 256 ^ rest.length ≤ n ∧ n < (b0.toNat + 1) * 256 ^ rest.length
  | 0, _, _, small => absurd small (Nat.not_lt_zero _)
  | fuel + 1, n, pos, small => by
    by_cases byte : n < 256
    · refine ⟨UInt8.ofNat n, [], by simp [Lynx.Binary.unsignedBytes, byte], ?_⟩
      have : (UInt8.ofNat n).toNat = n := by simp [Nat.mod_eq_of_lt byte]
      simp [this]
      omega
    · obtain ⟨b0, rest, eq, h1, lo, hi⟩ := bl_unsigned fuel (n / 256) (by omega) (by omega)
      refine ⟨b0, rest ++ [UInt8.ofNat (n % 256)], ?_, h1, ?_, ?_⟩
      · simp [Lynx.Binary.unsignedBytes, byte, eq]
      · rw [List.length_append, List.length_singleton, Nat.pow_succ, ← Nat.mul_assoc]
        exact (Nat.le_div_iff_mul_le (by decide)).1 lo
      · rw [List.length_append, List.length_singleton, Nat.pow_succ, ← Nat.mul_assoc]
        exact (Nat.div_lt_iff_lt_mul (by decide)).1 hi

theorem bl_bitSize (rest : List UInt8) : Term.Bitstring.bitSize ⟨rest.toArray⟩ 0 = rest.length * 8 := by
  unfold Term.Bitstring.bitSize
  split
  · rename_i h; simp [ByteArray.size] at h; simp [h]
  · simp [ByteArray.size]

theorem bl_log2 (b0 r n : Nat) (h1 : 1 ≤ b0) (lo : b0 * 256 ^ r ≤ n) (hi : n < (b0 + 1) * 256 ^ r) :
    Nat.log2 n = Nat.log2 b0 + 8 * r := by
  have p : 256 ^ r = 2 ^ (8 * r) := by rw [Nat.pow_mul]
  have a := Nat.log2_self_le (n := b0) (by omega)
  have b := Nat.lt_log2_self (n := b0)
  rw [p] at lo hi
  have n0 : n ≠ 0 := by
    have : 0 < b0 * 2 ^ (8 * r) := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    omega
  rw [Nat.log2_eq_iff n0]
  constructor
  · calc 2 ^ (Nat.log2 b0 + 8 * r) = 2 ^ Nat.log2 b0 * 2 ^ (8 * r) := Nat.pow_add _ _ _
      _ ≤ b0 * 2 ^ (8 * r) := Nat.mul_le_mul_right _ a
      _ ≤ n := lo
  · calc n < (b0 + 1) * 2 ^ (8 * r) := hi
      _ ≤ 2 ^ (Nat.log2 b0 + 1) * 2 ^ (8 * r) := Nat.mul_le_mul_right _ b
      _ = 2 ^ (Nat.log2 b0 + 8 * r + 1) := by rw [← Nat.pow_add]; congr 1; omega

theorem bit_length_code (n : Nat) (h : 1 ≤ n) :
    Elixir.Decimal.«bit_length/1» (.integer n) = .ok (.integer ((Nat.log2 n + 1 : Nat) : Int)) := by
  obtain ⟨b0, rest, eq, h1, lo, hi⟩ := bl_unsigned (n + 1) n h (by omega)
  have hlog := bl_log2 b0.toNat rest.length n h1 lo hi
  have hb := b0.toNat_lt
  have enc : Erlang.binary.«encode_unsigned/1» (.integer n) =
      .ok (.bitstring ⟨(b0 :: rest).toArray⟩ 0 (Term.Bitstring.valid_aligned _)) := by
    simp [Erlang.binary.«encode_unsigned/1», Int.not_lt.mpr (Int.natCast_nonneg n), eq, Lynx.Binary.binary]
  rw [Elixir.Decimal.«bit_length/1»]
  simp only [enc, bind, Except.bind]
  rw [Term.Bitstring.matchInteger_byte]
  simp only [Term.Bitstring.extract_some, Term.Bitstring.matchTail, Nat.mod_one]
  simp only [show (1 ≤ 1 ∧ 1 ≤ 256) by omega, beq_self_eq_true, Erlang.erlang.«bit_size/1», bl_bitSize]
  simp only [Lynx.Except.guard_eq, Erlang.erlang.«>=/2_integers», Lynx.Except.tryWith_ok]
  rw [hlog]
  generalize b0.toNat = b at *
  have b0' : b ≠ 0 := by omega
  have le := fun k => Nat.le_log2 (k := k) b0'
  have lt := fun k => Nat.log2_lt (k := k) b0'
  by_cases h128 : (128:Int) ≤ (b:Int)
  · simp [*]; have := (le 7).2 (by omega); have := (lt 8).2 (by omega); omega
  by_cases h64 : (64:Int) ≤ (b:Int)
  · simp [*]; have := (le 6).2 (by omega); have := (lt 7).2 (by omega); omega
  by_cases h32 : (32:Int) ≤ (b:Int)
  · simp [*]; have := (le 5).2 (by omega); have := (lt 6).2 (by omega); omega
  by_cases h16 : (16:Int) ≤ (b:Int)
  · simp [*]; have := (le 4).2 (by omega); have := (lt 5).2 (by omega); omega
  by_cases h8 : (8:Int) ≤ (b:Int)
  · simp [*]; have := (le 3).2 (by omega); have := (lt 4).2 (by omega); omega
  by_cases h4 : (4:Int) ≤ (b:Int)
  · simp [*]; have := (le 2).2 (by omega); have := (lt 3).2 (by omega); omega
  by_cases h2 : (2:Int) ≤ (b:Int)
  · simp [*]; have := (le 1).2 (by omega); have := (lt 2).2 (by omega); omega
  simp [*]; have := (lt 1).2 (by omega); omega

theorem bl_max_int (a b : Int) : Erlang.erlang.«max/2» (.integer a) (.integer b) = .ok (.integer (max a b)) := by
  simp only [Erlang.erlang.«max/2», Term.compare_integers, Except.ok.injEq]
  split <;> rename_i h <;> rw [Ordering.isGE_iff_ne_lt, Int.compare_eq_lt] at h <;> congr 1 <;> omega

theorem bl_bsl (a : Int) (s : Nat) :
    Erlang.erlang.«bsl/2» (.integer a) (.integer (s : Int)) = .ok (.integer (a * 2 ^ s)) := by
  show Except.ok (Term.integer (a <<< s)) = _
  rw [Int.shiftLeft_eq]

theorem bl_bsr (a : Int) (s : Nat) :
    Erlang.erlang.«bsr/2» (.integer a) (.integer (s : Int)) = .ok (.integer (a / 2 ^ s)) := by
  show Except.ok (Term.integer (a >>> s)) = _
  rw [Int.shiftRight_eq_div_pow, Int.natCast_pow]; rfl

theorem bl_down_lt (den num s : Nat) (hden : 1 ≤ den) (hs : num.log2 ≤ den.log2 + s) :
    num < den * 2 ^ (s + 1) :=
  calc num < 2 ^ (num.log2 + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ (den.log2 + (s + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ den.log2 * 2 ^ (s + 1) := Nat.pow_add _ _ _
    _ ≤ den * 2 ^ (s + 1) := Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))

theorem bl_down_le (den num k : Nat) (hnum : 1 ≤ num) (hk : den.log2 + k + 1 ≤ num.log2) :
    den * 2 ^ k ≤ num :=
  calc den * 2 ^ k ≤ 2 ^ (den.log2 + 1) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self)
    _ = 2 ^ (den.log2 + k + 1) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ num.log2 := Nat.pow_le_pow_right (by decide) hk
    _ ≤ num := Nat.log2_self_le (by omega)

theorem bl_up_lt (num B s : Nat) (hB : 1 ≤ B) (hs : num.log2 + s ≤ B.log2) : num * 2 ^ s < 2 * B :=
  calc num * 2 ^ s < 2 ^ (num.log2 + 1) * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))
    _ = 2 ^ (num.log2 + s + 1) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ (B.log2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 * 2 ^ B.log2 := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ 2 * B := Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

theorem bl_log2_le (a b : Nat) (ha : 1 ≤ a) (h : a ≤ b) : a.log2 ≤ b.log2 :=
  (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) h)

theorem bl_div_pow (x a : Nat) : (((x * 2 ^ a : Nat) : Int) / 2 ^ a) = ((x : Nat) : Int) := by
  rw [show ((2 : Int) ^ a) = ((2 ^ a : Nat) : Int) by simp, ← Int.natCast_ediv,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem scale_down_code (D0 num : Nat) (hD0 : 1 ≤ D0) (h : D0 * 2 ^ 52 ≤ num) :
    ∃ k : Nat, Elixir.Decimal.«scale_down/3» (.integer num) (.integer (D0 * 2 ^ 52 : Nat)) (.integer 52) =
      .ok (.tuple #[.integer (D0 * 2 ^ k : Nat), .integer (52 + k : Nat)]) ∧
      D0 * 2 ^ k * 2 ^ 52 ≤ num ∧ num < D0 * 2 ^ k * 2 ^ 53 := by
  have hden : 1 ≤ D0 * 2 ^ 52 := Nat.mul_pos hD0 (Nat.pow_pos (by decide))
  have hnum : 1 ≤ num := Nat.le_trans hden h
  unfold Elixir.Decimal.«scale_down/3»
  rw [bit_length_code num hnum, bit_length_code _ hden]
  generalize hd : D0 * 2 ^ 52 = den at *
  have ld := bl_log2_le _ _ hden h
  simp only [Lynx.Except.ok_bind, sub_int, bl_max_int]
  obtain ⟨s, hs⟩ : ∃ s : Nat,
      max (((num.log2 + 1 : Nat) : Int) - ((den.log2 + 1 : Nat) : Int)) 1 = (s : Int) :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hs1 : 1 ≤ s := by omega
  have hs2 : num.log2 ≤ den.log2 + s := by omega
  have hs3 : s = 1 ∨ den.log2 + s = num.log2 := by omega
  have e : (den : Int) * 2 ^ s = ((den * 2 ^ s : Nat) : Int) := by simp
  rw [hs, bl_bsl, Lynx.Except.ok_bind, e, gt_int, Lynx.Except.ok_bind]
  by_cases c : num < den * 2 ^ s
  · rw [tb_of_pos (by exact_mod_cast c)]
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have e2 : den * 2 ^ (k + 1) = D0 * 2 ^ k * 2 ^ 53 := by
      rw [← hd, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      rw [show 52 + (k + 1) = k + 53 by omega]
    simp only []
    rw [show (Term.integer 53) = Term.integer ((53 : Nat) : Int) from rfl, bl_bsr, Lynx.Except.ok_bind,
      add_int, Lynx.Except.ok_bind, sub_int, Lynx.Except.ok_bind, e2, bl_div_pow]
    refine ⟨k, ?_, ?_, ?_⟩
    · simp only [Lynx.Except.pure_eq_ok]
      rw [show (52 : Int) + ((k + 1 : Nat) : Int) - 1 = ((52 + k : Nat) : Int) by omega]
    · rw [Nat.mul_right_comm, hd]
      rcases Nat.eq_zero_or_pos k with k0 | k0
      · subst k0; simpa using h
      · exact bl_down_le den num k hnum (by omega)
    · rw [← e2]; exact c
  · rw [tb_of_neg (by exact_mod_cast c)]
    have e2 : den * 2 ^ s = D0 * 2 ^ s * 2 ^ 52 := by rw [← hd, Nat.mul_right_comm]
    simp only []
    rw [show (Term.integer 52) = Term.integer ((52 : Nat) : Int) from rfl, bl_bsr, Lynx.Except.ok_bind,
      add_int, Lynx.Except.ok_bind, e2, bl_div_pow]
    refine ⟨s, ?_, ?_, ?_⟩
    · simp only [Lynx.Except.pure_eq_ok]
      congr 4
    · rw [← e2]; omega
    · have := bl_down_lt den num s hden hs2
      rw [show D0 * 2 ^ s * 2 ^ 53 = den * 2 ^ (s + 1) by
        rw [← hd, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        rw [show s + 53 = 52 + (s + 1) by omega]]
      exact this

theorem scale_up_code (num B : Nat) (h1 : 1 ≤ num) (h : num < B) :
    ∃ k : Nat, Elixir.Decimal.«scale_up/3» (.integer num) (.integer B) (.integer 52) =
      .ok (.tuple #[.integer (num * 2 ^ k : Nat), .integer (52 - k : Int)]) ∧
      B ≤ num * 2 ^ k ∧ num * 2 ^ k < 2 * B := by
  have hB : 1 ≤ B := by omega
  have ld := bl_log2_le _ _ h1 (Nat.le_of_lt h)
  unfold Elixir.Decimal.«scale_up/3»
  simp only []
  rw [ge_int, guard_tb, ite_eq_right (by omega)]
  rw [bit_length_code B hB, bit_length_code num h1]
  simp only [Lynx.Except.ok_bind, sub_int]
  obtain ⟨s, hs⟩ : ∃ s : Nat, ((B.log2 + 1 : Nat) : Int) - ((num.log2 + 1 : Nat) : Int) = (s : Int) :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hs' : num.log2 + s = B.log2 := by omega
  have e : (num : Int) * 2 ^ s = ((num * 2 ^ s : Nat) : Int) := by simp
  rw [hs, bl_bsl, Lynx.Except.ok_bind, e, ge_int, Lynx.Except.ok_bind]
  by_cases c : B ≤ num * 2 ^ s
  · rw [tb_of_pos (by exact_mod_cast c)]
    simp only []
    refine ⟨s, by simp only [Lynx.Except.pure_eq_ok], c, bl_up_lt num B s hB (by omega)⟩
  · rw [tb_of_neg (by exact_mod_cast c)]
    simp only []
    rw [show (Term.integer 1) = Term.integer ((1 : Nat) : Int) from rfl, bl_bsl, Lynx.Except.ok_bind]
    have e3 : ((num * 2 ^ s : Nat) : Int) * 2 ^ 1 = ((num * 2 ^ (s + 1) : Nat) : Int) := by
      rw [Nat.pow_succ]; simp [Int.mul_assoc]
    rw [e3]
    refine ⟨s + 1, ?_, ?_, ?_⟩
    · rw [show (52 : Int) - (s : Int) - 1 = 52 - ((s + 1 : Nat) : Int) by omega]
      simp only [Lynx.Except.pure_eq_ok]
    · exact Nat.le_of_lt (bl_down_lt num B s h1 (by omega))
    · rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

end DecimalLaws
