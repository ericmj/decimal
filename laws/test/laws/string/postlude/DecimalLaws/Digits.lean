module

public import DecimalLaws.Basic

@[expose] public section

/-!
`coef_length/1` returns the number of decimal digits of a coefficient below `10^34`. Below
`10^18` it compares against a ladder of powers of ten; above, `integer_decimal_digit_count/1`
starts from an estimate made from `bit_length/1` and steps to the exact count.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem digits_unique (v a : Nat) (pos : 0 < v) (ha : 1 ≤ a) (lt : v < 10 ^ a) (ge : 10 ^ (a - 1) ≤ v) :
    (dg v).length = a := by
  have l1 := dg_len_pos v
  have l2 := dg_lt v
  have l3 := dg_ge v pos
  have mono : ∀ x y : Nat, x ≤ y → 10 ^ x ≤ 10 ^ y := fun x y h => Nat.pow_le_pow_right (by decide) h
  rcases Nat.lt_trichotomy (dg v).length a with h | h | h
  · have := mono (dg v).length (a - 1) (by omega); omega
  · exact h
  · have := mono a ((dg v).length - 1) (by omega); omega

theorem dg_small (v : Nat) (h : v < 10) : (dg v).length = 1 := by
  rw [dg_eq]; simp [h]

theorem coef_length_ladder (v : Nat) (h : v < 10 ^ 18) :
    Elixir.Decimal.«coef_length/1» (.integer v) = .ok (.integer (dg v).length) := by
  have : v < 10 ∨ (10 ^ 1 ≤ v ∧ v < 10 ^ 2) ∨ (10 ^ 2 ≤ v ∧ v < 10 ^ 3) ∨ (10 ^ 3 ≤ v ∧ v < 10 ^ 4) ∨
      (10 ^ 4 ≤ v ∧ v < 10 ^ 5) ∨ (10 ^ 5 ≤ v ∧ v < 10 ^ 6) ∨ (10 ^ 6 ≤ v ∧ v < 10 ^ 7) ∨
      (10 ^ 7 ≤ v ∧ v < 10 ^ 8) ∨ (10 ^ 8 ≤ v ∧ v < 10 ^ 9) ∨ (10 ^ 9 ≤ v ∧ v < 10 ^ 10) ∨
      (10 ^ 10 ≤ v ∧ v < 10 ^ 11) ∨ (10 ^ 11 ≤ v ∧ v < 10 ^ 12) ∨ (10 ^ 12 ≤ v ∧ v < 10 ^ 13) ∨
      (10 ^ 13 ≤ v ∧ v < 10 ^ 14) ∨ (10 ^ 14 ≤ v ∧ v < 10 ^ 15) ∨ (10 ^ 15 ≤ v ∧ v < 10 ^ 16) ∨
      (10 ^ 16 ≤ v ∧ v < 10 ^ 17) ∨ (10 ^ 17 ≤ v ∧ v ≤ 576460752303423487) ∨
      (576460752303423487 < v ∧ v < 10 ^ 18) := by omega
  rw [Elixir.Decimal.«coef_length/1»]
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [dg_small v h]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t]
    simp
  · rw [digits_unique v 2 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 3 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 4 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 5 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 6 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 7 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 8 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 9 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 10 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 11 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 12 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 13 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 14 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 15 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 16 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 17 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 18 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp
  · rw [digits_unique v 18 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_t, ite_f]
    simp

theorem unsignedBytes_length : ∀ (fuel n k : Nat), 1 ≤ k → n < 256 ^ k →
    (Lynx.Binary.unsignedBytes fuel n).length ≤ k
  | 0, _, _, _, _ => by simp [Lynx.Binary.unsignedBytes]
  | fuel + 1, n, k, hk, hn => by
    rw [Lynx.Binary.unsignedBytes]
    split
    · simp; omega
    · have k2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with h | h
        · have : k = 1 := by omega
          subst this; simp at hn; omega
        · exact h
      have hd : n / 256 < 256 ^ (k - 1) := by
        have e : 256 ^ (k - 1) * 256 = 256 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (by decide), e]
        exact hn
      have := unsignedBytes_length fuel (n / 256) (k - 1) (by omega) hd
      simp; omega

theorem unsignedBytes_ne_nil (fuel n : Nat) : Lynx.Binary.unsignedBytes (fuel + 1) n ≠ [] := by
  rw [Lynx.Binary.unsignedBytes]; split <;> simp

theorem bit_length_code (v : Nat) (h : v < 256 ^ 15) :
    ∃ B : Int, Elixir.Decimal.«bit_length/1» (.integer v) = .ok (.integer B) ∧ 1 ≤ B ∧ B ≤ 120 := by
  have len := unsignedBytes_length (v + 1) v 15 (by decide) h
  have ne := unsignedBytes_ne_nil v v
  generalize hb : (Lynx.Binary.unsignedBytes (v + 1) v).reverse = bytes
  have lenb : bytes.length ≤ 15 := by rw [← hb]; simpa using len
  have neb : bytes ≠ [] := by rw [← hb]; simpa using ne
  obtain ⟨b, r, rfl⟩ : ∃ b r, bytes = b :: r := by
    cases bytes with
    | nil => exact absurd rfl neb
    | cons b r => exact ⟨b, r, rfl⟩
  have enc : Erlang.binary.«encode_unsigned/1» (.integer v) =
      .ok (.bitstring ⟨(b :: r).toArray⟩ 0 (Term.Bitstring.valid_aligned _)) := by
    simp [Erlang.binary.«encode_unsigned/1», hb, Lynx.Binary.binary]
    omega
  rw [Elixir.Decimal.«bit_length/1»]
  simp only [enc, Lynx.Except.ok_bind, Term.Bitstring.matchInteger_byte, Term.Bitstring.extract_some]
  have tail :
      Term.Bitstring.matchTail (Term.bitstring ⟨r.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) (.atom "all") 1 =
        true := by
    simp [Term.Bitstring.matchTail, Nat.mod_one]
  have size : Erlang.erlang.«bit_size/1» (Term.bitstring ⟨r.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) =
      .ok (.integer (r.length * 8 : Nat)) := by
    simp [Erlang.erlang.«bit_size/1», Term.Bitstring.bitSize, ByteArray.size]
    split <;> simp_all
  simp only [tail, size, Lynx.Except.ok_bind]
  have hb8 := b.toNat_lt
  simp at lenb
  have : 128 ≤ b.toNat ∨ (64 ≤ b.toNat ∧ b.toNat < 128) ∨ (32 ≤ b.toNat ∧ b.toNat < 64) ∨
      (16 ≤ b.toNat ∧ b.toNat < 32) ∨ (8 ≤ b.toNat ∧ b.toNat < 16) ∨ (4 ≤ b.toNat ∧ b.toNat < 8) ∨
      (2 ≤ b.toNat ∧ b.toNat < 4) ∨ b.toNat < 2 := by omega
  rcases this with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [Erlang.erlang.«>=/2_integers», ite_t, ite_f, Lynx.Except.guard_eq,
      Lynx.Except.tryWith_ok] <;>
    exact ⟨_, rfl, by omega, by omega⟩

theorem pow_mono (x y : Nat) (h : x ≤ y) : 10 ^ x ≤ 10 ^ y := Nat.pow_le_pow_right (by decide) h

theorem idc2_step (v d : Nat) (hd : d ≤ 40) :
    Elixir.Decimal.«integer_decimal_digit_count/2» (.integer v) (.integer d) =
      if 10 ^ d ≤ v then Elixir.Decimal.«integer_decimal_digit_count/2» (.integer v) (.integer (d + 1 : Nat))
      else if 1 < d ∧ v < 10 ^ (d - 1) then
        Elixir.Decimal.«integer_decimal_digit_count/2» (.integer v) (.integer (d - 1 : Nat))
      else .ok (.integer d) := by
  rw [Elixir.Decimal.«integer_decimal_digit_count/2».eq_def]
  simp only [pow10_code d, Lynx.Except.ok_bind, Erlang.erlang.«>=/2_integers»]
  by_cases big : 10 ^ d ≤ v
  · have : (10 : Int) ^ d ≤ v := by exact_mod_cast big
    simp [this, big]
  · have : ¬ (10 : Int) ^ d ≤ v := by exact_mod_cast big
    simp only [this, big, ↓reduceIte, Erlang.erlang.«>/2_integers»]
    by_cases one : 1 < d
    · have e : ((d : Int) - 1) = ((d - 1 : Nat) : Int) := by omega
      simp only [show (1 : Int) < d by omega, ↓reduceIte, Erlang.erlang.«-/2_integers»,
        Lynx.Except.ok_bind, e, pow10_code (d - 1), Erlang.erlang.«</2_integers»]
      by_cases small : v < 10 ^ (d - 1)
      · have : (v : Int) < 10 ^ (d - 1) := by exact_mod_cast small
        simp [this, small, one]
      · have : ¬ (v : Int) < 10 ^ (d - 1) := by exact_mod_cast small
        simp [this, small]
    · simp [show ¬ (1 : Int) < d by omega, one]

theorem idc2_up (v : Nat) (pos : 0 < v) (hD : (dg v).length ≤ 34) :
    ∀ n d, (dg v).length - d = n → 1 ≤ d → d ≤ (dg v).length →
      Elixir.Decimal.«integer_decimal_digit_count/2» (.integer v) (.integer d) = .ok (.integer (dg v).length) := by
  have lt := dg_lt v
  have ge := dg_ge v pos
  intro n
  induction n with
  | zero =>
    intro d h1 h2 h3
    have : d = (dg v).length := by omega
    subst this
    rw [idc2_step v _ (by omega)]
    have : ¬ 10 ^ (dg v).length ≤ v := by omega
    simp only [this, ↓reduceIte]
    have : ¬ v < 10 ^ ((dg v).length - 1) := by omega
    simp [this]
  | succ n ih =>
    intro d h1 h2 h3
    rw [idc2_step v _ (by omega)]
    have : 10 ^ d ≤ v := Nat.le_trans (pow_mono d ((dg v).length - 1) (by omega)) ge
    simp only [this, ↓reduceIte]
    exact ih (d + 1) (by omega) (by omega) (by omega)

theorem idc2_down (v : Nat) (pos : 0 < v) :
    ∀ n d, d - (dg v).length = n → (dg v).length ≤ d → d ≤ 40 →
      Elixir.Decimal.«integer_decimal_digit_count/2» (.integer v) (.integer d) = .ok (.integer (dg v).length) := by
  have lt := dg_lt v
  have ge := dg_ge v pos
  have l1 := dg_len_pos v
  intro n
  induction n with
  | zero =>
    intro d h1 h2 h3
    have : d = (dg v).length := by omega
    subst this
    rw [idc2_step v _ (by omega)]
    have : ¬ 10 ^ (dg v).length ≤ v := by omega
    simp only [this, ↓reduceIte]
    have : ¬ v < 10 ^ ((dg v).length - 1) := by omega
    simp [this]
  | succ n ih =>
    intro d h1 h2 h3
    rw [idc2_step v _ (by omega)]
    have m := pow_mono (dg v).length (d - 1) (by omega)
    have : ¬ 10 ^ d ≤ v := by have := pow_mono (d - 1) d (by omega); omega
    simp only [this, ↓reduceIte]
    have : 1 < d ∧ v < 10 ^ (d - 1) := ⟨by omega, by omega⟩
    simp only [this, and_self, ↓reduceIte]
    exact ih (d - 1) (by omega) (by omega) (by omega)

theorem idc2_code (v d : Nat) (pos : 0 < v) (hD : (dg v).length ≤ 34) (h1 : 1 ≤ d) (h2 : d ≤ 40) :
    Elixir.Decimal.«integer_decimal_digit_count/2» (.integer v) (.integer d) = .ok (.integer (dg v).length) := by
  rcases Nat.le_total d (dg v).length with h | h
  · exact idc2_up v pos hD _ d rfl h1 h
  · exact idc2_down v pos _ d rfl h h2

theorem coef_length_code (v : Nat) (h : v < 10 ^ 34) :
    Elixir.Decimal.«coef_length/1» (.integer v) = .ok (.integer (dg v).length) := by
  by_cases small : v < 10 ^ 18
  · exact coef_length_ladder v small
  have pos : 0 < v := by omega
  have hD : (dg v).length ≤ 34 := by
    have := dg_ge v pos
    rcases Nat.lt_or_ge 34 (dg v).length with c | c
    · have := pow_mono 34 ((dg v).length - 1) (by omega); omega
    · exact c
  obtain ⟨B, hB, b1, b2⟩ := bit_length_code v (by omega)
  rw [Elixir.Decimal.«coef_length/1»]
  simp (disch := omega) only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», ite_f,
    Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
  simp only [Term.false]
  have td : ((B - 1) * 84732411018728).tdiv 281474976710656 = (B - 1) * 84732411018728 / 281474976710656 :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  obtain ⟨d0, hd0, r1, r2⟩ : ∃ d0 : Nat, (((B - 1) * 84732411018728).tdiv 281474976710656 + 1 : Int) = d0 ∧
      1 ≤ d0 ∧ d0 ≤ 40 :=
    ⟨((B - 1) * 84732411018728 / 281474976710656 + 1).toNat, by omega, by omega, by omega⟩
  simp [Elixir.Decimal.«integer_decimal_digit_count/1», hB, hd0, idc2_code v d0 pos hD r1 r2]

end DecimalLaws
