module

public import Lynx
public import DecimalLaws.Digits
public import Elixir.Decimal.NormalizeLawsTest
public import Elixir.DecimalLaws
public import Erlang.program

@[expose] public section

open Lynx

/-!
The pure helpers `normalize/1` runs, related to the models in `DecimalLaws.Digits`:
`strip_trailing_zeros/2` computes `strip`, and `coef_length/1` computes `ndigits`
for every coefficient below 10^34, including the ones from 10^18 up that go
through `integer_decimal_digit_count/1` and the bit length of
`:binary.encode_unsigned/1`.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem pow10_small (n : Nat) (h : n ≤ 40) : «pow10/1» (.integer n) = .ok (.integer ((10 : Int) ^ n)) := by
  iterate 41
    rcases n with _ | n
    · rw [«pow10/1».eq_def]; rfl
  omega

theorem test_pow10 (n : Nat) :
    Elixir.DecimalLaws.«pow10/1» (.integer n) = .ok (.integer ((10 : Int) ^ n)) := by
  induction n with
  | zero => rw [Elixir.DecimalLaws.«pow10/1».eq_def]; rfl
  | succ n ih =>
    rw [Elixir.DecimalLaws.«pow10/1».eq_def]
    split
    · rename_i h; simp at h; omega
    · simp [ih, Int.pow_succ, Int.mul_comm]

theorem strip_one_code (c : Nat) (e : Int) :
    «strip_trailing_zeros_one/2» (.integer c) (.integer e) =
      .ok (.tuple #[.integer (strip c e).1, .integer (strip c e).2]) := by
  induction c using Nat.strongRecOn generalizing e with
  | ind c ih =>
    rw [«strip_trailing_zeros_one/2».eq_def]
    split
    · rename_i h
      simp at h; subst h
      simp [strip]
    · rename_i hne
      have hne' : c ≠ 0 := by intro h; subst h; exact hne rfl
      by_cases h10 : c % 10 = 0
      · have h10' : (c : Int) % 10 = 0 := by omega
        have hdiv : (c : Int) / 10 = ((c / 10 : Nat) : Int) := by omega
        simp [h10']
        rw [hdiv, ih (c / 10) (by omega), strip_step c e hne' h10]
      · have h10' : ¬ (c : Int) % 10 = 0 := by omega
        simp [h10']
        rw [strip_self c e h10]
        exact ⟨rfl, rfl⟩

theorem strip_code (c : Nat) (e : Int) :
    «strip_trailing_zeros/2» (.integer c) (.integer e) =
      .ok (.tuple #[.integer (strip c e).1, .integer (strip c e).2]) := by
  induction c using Nat.strongRecOn generalizing e with
  | ind c ih =>
    rw [«strip_trailing_zeros/2».eq_def]
    by_cases big : 10000000000000000 ≤ c
    · have big' : (10000000000000000 : Int) ≤ c := by omega
      by_cases z : c % 10000000000000000 = 0
      · have z' : (c : Int) % 10000000000000000 = 0 := by omega
        have hdiv : (c : Int) / 10000000000000000 = ((c / 10000000000000000 : Nat) : Int) := by omega
        simp [big', z']
        rw [hdiv, ih _ (by omega)]
        have q : c = (c / 10000000000000000) * 10 ^ 16 := by omega
        conv => rhs; rw [q]
        rw [strip_mul _ (by omega)]
        rfl
      · have z' : ¬ (c : Int) % 10000000000000000 = 0 := by omega
        simp [big']
        split
        · rename_i h; simp at h; omega
        · exact strip_one_code c e
    · have big' : ¬ (10000000000000000 : Int) ≤ c := by omega
      simp [big']
      exact strip_one_code c e

theorem ub_ne (fuel n : Nat) : Lynx.Binary.unsignedBytes (fuel + 1) n ≠ [] := by
  simp only [Lynx.Binary.unsignedBytes]
  split <;> simp

theorem ub_len : ∀ (fuel n k : Nat), 1 ≤ k → n < 256 ^ k →
    (Lynx.Binary.unsignedBytes fuel n).length ≤ k := by
  intro fuel
  induction fuel with
  | zero => intro n k _ _; simp [Lynx.Binary.unsignedBytes]
  | succ fuel ih =>
    intro n k one lt
    simp only [Lynx.Binary.unsignedBytes]
    split
    · simp; omega
    · rename_i big
      have two : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with h | h
        · have : k = 1 := by omega
          subst this; simp at lt; omega
        · exact h
      have := ih (n / 256) (k - 1) (by omega) (by
        have p : 256 ^ k = 256 ^ (k - 1) * 256 := by rw [← Nat.pow_succ]; congr 1; omega
        omega)
      simp; omega

theorem bit_length_code (c : Nat) (lt : c < 10 ^ 34) :
    ∃ B : Int, «bit_length/1» (.integer c) = .ok (.integer B) ∧ 1 ≤ B ∧ B ≤ 120 := by
  have len := ub_len (c + 1) c 15 (by omega) (by omega)
  have ne := ub_ne c c
  obtain ⟨b, bs, eq⟩ : ∃ b bs, (Lynx.Binary.unsignedBytes (c + 1) c).reverse = b :: bs := by
    cases h : (Lynx.Binary.unsignedBytes (c + 1) c).reverse with
    | nil => simp at h; exact absurd h ne
    | cons b bs => exact ⟨b, bs, rfl⟩
  have bslen : bs.length ≤ 14 := by
    have := congrArg List.length eq
    simp at this; omega
  have enc : Erlang.binary.«encode_unsigned/1» (.integer c) =
      .ok (.bitstring ⟨(b :: bs).toArray⟩ 0 (Term.Bitstring.valid_aligned _)) := by
    have : ¬ ((c : Int) < 0) := by omega
    simp [Erlang.binary.«encode_unsigned/1», eq, Lynx.Binary.binary, this]
  simp only [«bit_length/1», enc, Except.ok_bind, Term.Bitstring.matchInteger_byte,
    Term.Bitstring.extract_some]
  have tail : Term.Bitstring.matchTail (.bitstring ⟨bs.toArray⟩ 0 (Term.Bitstring.valid_aligned _))
      (.atom "all") 1 = true := by
    simp [Term.Bitstring.matchTail, Nat.mod_one]
  have size : Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 = bs.length * 8 := by
    unfold Term.Bitstring.bitSize; split <;> simp_all [ByteArray.size]
  simp only [tail, Erlang.erlang.«bit_size/1», size, Except.ok_bind]
  have hb := b.toNat_lt
  simp
  by_cases h1 : (128 : Int) ≤ b.toNat
  · simp [h1]; omega
  by_cases h2 : (64 : Int) ≤ b.toNat
  · simp [h1, h2]; omega
  by_cases h3 : (32 : Int) ≤ b.toNat
  · simp [h1, h2, h3]; omega
  by_cases h4 : (16 : Int) ≤ b.toNat
  · simp [h1, h2, h3, h4]; omega
  by_cases h5 : (8 : Int) ≤ b.toNat
  · simp [h1, h2, h3, h4, h5]; omega
  by_cases h6 : (4 : Int) ≤ b.toNat
  · simp [h1, h2, h3, h4, h5, h6]; omega
  by_cases h7 : (2 : Int) ≤ b.toNat
  · simp [h1, h2, h3, h4, h5, h6, h7]; omega
  · simp [h1, h2, h3, h4, h5, h6, h7]; omega

theorem idc2_code (c : Nat) (pos : 0 < c) (lt : c < 10 ^ 34) :
    ∀ n d : Nat, (d - ndigits c) + (ndigits c - d) = n → 1 ≤ d → d ≤ 40 →
      «integer_decimal_digit_count/2» (.integer c) (.integer d) = .ok (.integer (ndigits c)) := by
  have D1 := ndigits_pos c
  have D34 := ndigits_le_of_lt c 34 (by omega) lt
  have lo := ndigits_le c pos
  have hi := ndigits_lt c
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro d hn d1 d40
  rw [«integer_decimal_digit_count/2».eq_def]
  have sub : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  have e1 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by push_cast; rfl
  have e2 : ((10 : Int) ^ (d - 1)) = ((10 ^ (d - 1) : Nat) : Int) := by push_cast; rfl
  simp only [pow10_small d d40, Erlang.erlang.«>=/2_integers», Except.ok_bind, e1]
  by_cases up : 10 ^ d ≤ c
  · have up' : ((10 ^ d : Nat) : Int) ≤ c := by omega
    have dlt : d < ndigits c := by
      have : 10 ^ d < 10 ^ ndigits c := by omega
      exact (Nat.pow_lt_pow_iff_right (by omega)).mp this
    simp only [up', ite_true, Erlang.erlang.«+/2_integers», Except.ok_bind]
    have add : (d : Int) + 1 = ((d + 1 : Nat) : Int) := by push_cast; rfl
    rw [add]
    exact ih _ (by omega) (d + 1) rfl (by omega) (by omega)
  · have up' : ¬ ((10 ^ d : Nat) : Int) ≤ c := by omega
    simp only [up', ite_false]
    by_cases down : 1 < d ∧ c < 10 ^ (d - 1)
    · have down' : (1 : Int) < d := by omega
      have down'' : (c : Int) < ((10 ^ (d - 1) : Nat) : Int) := by omega
      have dgt : ndigits c ≤ d - 1 := ndigits_le_of_lt c (d - 1) (by omega) down.2
      simp only [Erlang.erlang.«>/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«</2_integers»,
        Except.ok_bind, down', ite_true, sub, pow10_small (d - 1) (by omega), e2, down'']
      exact ih _ (by omega) (d - 1) rfl (by omega) (by omega)
    · have eq : ndigits c = d := by
        apply ndigits_unique d c d1 _ (by omega)
        rcases Nat.lt_or_ge 1 d with h | h
        · omega
        · have : d = 1 := by omega
          subst this; simp; omega
      rcases Nat.lt_or_ge 1 d with h | h
      · have down' : (1 : Int) < d := by omega
        have down'' : ¬ (c : Int) < ((10 ^ (d - 1) : Nat) : Int) := by omega
        simp only [Erlang.erlang.«>/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«</2_integers»,
          Except.ok_bind, down', ite_true, ite_false, sub, pow10_small (d - 1) (by omega),
          e2, down'', eq, Term.true, Term.false, Except.andAlso_true, Except.pure_eq_ok]
      · have down' : ¬ (1 : Int) < d := by omega
        simp [down', eq]

theorem idc1_code (c : Nat) (pos : 0 < c) (lt : c < 10 ^ 34) :
    «integer_decimal_digit_count/1» (.integer c) = .ok (.integer (ndigits c)) := by
  obtain ⟨B, hB, B1, B120⟩ := bit_length_code c lt
  simp only [«integer_decimal_digit_count/1», hB, Except.ok_bind, Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«*/2_integers»]
  rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide)]
  simp only [Except.ok_bind, Erlang.erlang.«+/2_integers»]
  have : (B - 1) * 84732411018728 / 281474976710656 + 1 =
      (((B - 1) * 84732411018728 / 281474976710656 + 1).toNat : Int) := by omega
  rw [this]
  exact idc2_code c pos lt _ _ rfl (by omega) (by omega)

theorem guard_true {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "true")) body next = body () := id rfl

theorem guard_false {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "false")) body next = next () := id rfl

/-- Reduces the rungs of `coef_length/1` decided by the given comparisons. -/
syntax "ladder_simp" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ladder_simp [$hs,*]) => `(tactic| (simp only [Erlang.erlang.«</2_integers»,
      Erlang.erlang.«=</2_integers», guard_true, guard_false, ite_true, ite_false, Except.ok_bind,
      Term.true, Term.false, Except.pure_eq_ok, $hs,*]) <;> rfl)

theorem coef_length_code (c : Nat) (pos : 0 < c) (lt : c < 10 ^ 34) :
    «coef_length/1» (.integer c) = .ok (.integer (ndigits c)) := by
  unfold «coef_length/1»
  by_cases g1 : c < 1000000000
  · have g1' : (c : Int) < 1000000000 := by omega
    by_cases r1 : c < 10
    · have r1' : (c : Int) < 10 := by omega
      rw [ndigits_unique 1 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', r1']
    have r1' : ¬ (c : Int) < 10 := by omega
    by_cases r2 : c < 100
    · have r2' : (c : Int) < 100 := by omega
      rw [ndigits_unique 2 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', r1', r2']
    have r2' : ¬ (c : Int) < 100 := by omega
    by_cases r3 : c < 1000
    · have r3' : (c : Int) < 1000 := by omega
      rw [ndigits_unique 3 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', r1', r2', r3']
    have r3' : ¬ (c : Int) < 1000 := by omega
    by_cases r4 : c < 10000
    · have r4' : (c : Int) < 10000 := by omega
      rw [ndigits_unique 4 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', r1', r2', r3', r4']
    have r4' : ¬ (c : Int) < 10000 := by omega
    by_cases r5 : c < 100000
    · have r5' : (c : Int) < 100000 := by omega
      rw [ndigits_unique 5 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', r1', r2', r3', r4', r5']
    have r5' : ¬ (c : Int) < 100000 := by omega
    by_cases r6 : c < 1000000
    · have r6' : (c : Int) < 1000000 := by omega
      rw [ndigits_unique 6 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', r1', r2', r3', r4', r5', r6']
    have r6' : ¬ (c : Int) < 1000000 := by omega
    by_cases r7 : c < 10000000
    · have r7' : (c : Int) < 10000000 := by omega
      rw [ndigits_unique 7 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', r1', r2', r3', r4', r5', r6', r7']
    have r7' : ¬ (c : Int) < 10000000 := by omega
    by_cases r8 : c < 100000000
    · have r8' : (c : Int) < 100000000 := by omega
      rw [ndigits_unique 8 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', r1', r2', r3', r4', r5', r6', r7', r8']
    have r8' : ¬ (c : Int) < 100000000 := by omega
    rw [ndigits_unique 9 c (by omega) (by simp; omega) (by simp; omega)]
    ladder_simp [g1', r1', r2', r3', r4', r5', r6', r7', r8']
  · have g1' : ¬ (c : Int) < 1000000000 := by omega
    by_cases g2 : c ≤ 576460752303423487
    · have g2' : (c : Int) ≤ 576460752303423487 := by omega
      by_cases r10 : c < 10000000000
      · have r10' : (c : Int) < 10000000000 := by omega
        rw [ndigits_unique 10 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', r10']
      have r10' : ¬ (c : Int) < 10000000000 := by omega
      by_cases r11 : c < 100000000000
      · have r11' : (c : Int) < 100000000000 := by omega
        rw [ndigits_unique 11 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', r10', r11']
      have r11' : ¬ (c : Int) < 100000000000 := by omega
      by_cases r12 : c < 1000000000000
      · have r12' : (c : Int) < 1000000000000 := by omega
        rw [ndigits_unique 12 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', r10', r11', r12']
      have r12' : ¬ (c : Int) < 1000000000000 := by omega
      by_cases r13 : c < 10000000000000
      · have r13' : (c : Int) < 10000000000000 := by omega
        rw [ndigits_unique 13 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', r10', r11', r12', r13']
      have r13' : ¬ (c : Int) < 10000000000000 := by omega
      by_cases r14 : c < 100000000000000
      · have r14' : (c : Int) < 100000000000000 := by omega
        rw [ndigits_unique 14 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', r10', r11', r12', r13', r14']
      have r14' : ¬ (c : Int) < 100000000000000 := by omega
      by_cases r15 : c < 1000000000000000
      · have r15' : (c : Int) < 1000000000000000 := by omega
        rw [ndigits_unique 15 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', r10', r11', r12', r13', r14', r15']
      have r15' : ¬ (c : Int) < 1000000000000000 := by omega
      by_cases r16 : c < 10000000000000000
      · have r16' : (c : Int) < 10000000000000000 := by omega
        rw [ndigits_unique 16 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', r10', r11', r12', r13', r14', r15', r16']
      have r16' : ¬ (c : Int) < 10000000000000000 := by omega
      by_cases r17 : c < 100000000000000000
      · have r17' : (c : Int) < 100000000000000000 := by omega
        rw [ndigits_unique 17 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', r10', r11', r12', r13', r14', r15', r16', r17']
      have r17' : ¬ (c : Int) < 100000000000000000 := by omega
      rw [ndigits_unique 18 c (by omega) (by simp; omega) (by simp; omega)]
      ladder_simp [g1', g2', r10', r11', r12', r13', r14', r15', r16', r17']
    · have g2' : ¬ (c : Int) ≤ 576460752303423487 := by omega
      by_cases g3 : c < 1000000000000000000
      · have g3' : (c : Int) < 1000000000000000000 := by omega
        rw [ndigits_unique 18 c (by omega) (by simp; omega) (by simp; omega)]
        ladder_simp [g1', g2', g3']
      · have g3' : ¬ (c : Int) < 1000000000000000000 := by omega
        ladder_simp [g1', g2', g3', idc1_code c pos lt]

end DecimalLaws
