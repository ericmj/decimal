module

public import Lynx
public import Elixir.Decimal

@[expose] public section

open Lynx

/-!
The digit counts and powers of ten `Decimal` computes. `pow10/1` is `10 ^ n`
for every natural `n`, and `coef_length/1` is `nd`, the number of decimal
digits, for every natural coefficient: the literal ladder below `10 ^ 18`, and
above it the search `integer_decimal_digit_count/2`, which moves its estimate
one digit at a time towards `nd` from any start of at least one digit.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem pow10_small (n : Nat) (h : n ≤ 104) : «pow10/1» (.integer n) = .ok (.integer (10 ^ n)) := by
  rw [«pow10/1».eq_def]
  repeat (split <;> (try (rename_i heq; simp only [Term.integer.injEq] at heq; norm_cast at heq; subst heq; rfl)))
  simp at *
  omega

theorem pow10_spec (n : Nat) : «pow10/1» (.integer n) = .ok (.integer (10 ^ n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 104
    · exact pow10_small n h
    · rw [«pow10/1».eq_def]
      repeat (split <;> (try (rename_i heq; simp at heq; omega)))
      have ih := ih (n / 2) (by omega)
      have bsr : Erlang.erlang.«bsr/2» (.integer n) (.integer 1) = .ok (.integer ↑(n / 2)) := by
        show Except.ok _ = _
        simp [Int.shiftRight_eq_div_pow]
      have band : Erlang.erlang.«band/2» (.integer n) (.integer 1) = .ok (.integer ↑(n % 2)) := by
        show Except.ok _ = _
        simp [Nat.and_one_is_mod]
      dsimp only
      simp only [Erlang.erlang.«>/2_integers», show (104 : Int) < n by omega, ↓reduceIte]
      simp only [Lynx.Term.«true», Lynx.Except.guard_ok, bsr, ih, band, Lynx.Except.ok_bind,
        Erlang.erlang.«*/2_integers», Erlang.erlang.«==/2_integers»]
      by_cases hp : n % 2 = 1
      · simp only [show ((n % 2 : Nat) : Int) = 1 by omega, ↓reduceIte]
        show Except.ok _ = _
        rw [← Int.pow_add, ← Int.pow_succ]
        congr 3; omega
      · simp only [show ¬ ((n % 2 : Nat) : Int) = 1 by omega, ↓reduceIte, Lynx.Term.«false»]
        show Except.ok _ = _
        rw [← Int.pow_add]
        congr 3; omega

/-- The number of decimal digits of a natural number, `1` for zero. -/
def nd (c : Nat) : Nat := if c < 10 then 1 else nd (c / 10) + 1
  decreasing_by omega

theorem nd_spec (c : Nat) : 1 ≤ nd c ∧ c < 10 ^ nd c ∧ (nd c = 1 ∨ 10 ^ (nd c - 1) ≤ c) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [nd]
    split
    · simp; omega
    · obtain ⟨h1, h2, h3⟩ := ih (c / 10) (by omega)
      refine ⟨by omega, ?_, .inr ?_⟩
      · rw [Nat.pow_succ]; omega
      · simp only [Nat.add_sub_cancel]
        rcases h3 with h3 | h3
        · rw [h3]; simp; omega
        · have : 10 ^ (nd (c / 10) - 1) * 10 = 10 ^ nd (c / 10) := by
            rw [← Nat.pow_succ]; congr 1; omega
          omega

theorem nd_unique (c k : Nat) (hk : 1 ≤ k) (hi : c < 10 ^ k) (lo : k = 1 ∨ 10 ^ (k - 1) ≤ c) :
    nd c = k := by
  obtain ⟨h1, h2, h3⟩ := nd_spec c
  by_cases e : nd c = k
  · exact e
  · exfalso
    rcases Nat.lt_or_gt_of_ne e with l | l
    · -- nd c < k, so 10^(nd c) ≤ 10^(k-1) ≤ c
      rcases lo with lo | lo
      · omega
      · have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show nd c ≤ k - 1 by omega)
        omega
    · rcases h3 with h3 | h3
      · omega
      · have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show k ≤ nd c - 1 by omega)
        omega

theorem ipow_le {a b : Nat} (h : a ≤ b) : (10 : Int) ^ a ≤ 10 ^ b := by
  have := Nat.pow_le_pow_right (show 0 < 10 by decide) h
  have h' : ((10 ^ a : Nat) : Int) ≤ ((10 ^ b : Nat) : Int) := by exact_mod_cast this
  simpa [Int.natCast_pow] using h'

theorem nd_int (c : Nat) :
    1 ≤ nd c ∧ (c : Int) < 10 ^ nd c ∧ (nd c = 1 ∨ (10 : Int) ^ (nd c - 1) ≤ c) := by
  obtain ⟨h1, h2, h3⟩ := nd_spec c
  refine ⟨h1, ?_, ?_⟩
  · have : ((c : Nat) : Int) < ((10 ^ nd c : Nat) : Int) := by exact_mod_cast h2
    simpa [Int.natCast_pow] using this
  · rcases h3 with h3 | h3
    · exact .inl h3
    · right
      have : ((10 ^ (nd c - 1) : Nat) : Int) ≤ ((c : Nat) : Int) := by exact_mod_cast h3
      simpa [Int.natCast_pow] using this

theorem nd_unique_int (c k : Nat) (hk : 1 ≤ k) (hi : (c : Int) < 10 ^ k)
    (lo : k = 1 ∨ (10 : Int) ^ (k - 1) ≤ c) : nd c = k := by
  apply nd_unique c k hk
  · have : ((c : Nat) : Int) < ((10 ^ k : Nat) : Int) := by simpa [Int.natCast_pow] using hi
    exact_mod_cast this
  · rcases lo with lo | lo
    · exact .inl lo
    · right
      have : ((10 ^ (k - 1) : Nat) : Int) ≤ ((c : Nat) : Int) := by simpa [Int.natCast_pow] using lo
      exact_mod_cast this

theorem idc2_spec (m : Nat) : ∀ (k : Nat) (d : Nat), 1 ≤ d →
    (if d ≤ nd m then nd m - d else d - nd m) = k →
    «integer_decimal_digit_count/2» (.integer m) (.integer d) = .ok (.integer (nd m)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro d hd hk
    obtain ⟨n1, n2, n3⟩ := nd_int m
    rw [«integer_decimal_digit_count/2».eq_def]
    simp only [pow10_spec, Lynx.Except.ok_bind, Erlang.erlang.«>=/2_integers»]
    by_cases big : (10 : Int) ^ d ≤ m
    · simp only [big, ↓reduceIte, Lynx.Term.«true», Erlang.erlang.«+/2_integers»]
      have lt : d < nd m := by
        by_cases c : d < nd m
        · exact c
        · have := ipow_le (show nd m ≤ d by omega)
          omega
      have := ih (nd m - (d + 1)) (by split at hk <;> omega) (d + 1) (by omega) (by split <;> omega)
      simpa using this
    · simp only [big, ↓reduceIte, Lynx.Term.«false»]
      by_cases d1 : 1 < d
      · simp only [Erlang.erlang.«>/2_integers», show (1 : Int) < d by omega, ↓reduceIte,
          Lynx.Term.«true», Lynx.Except.andAlso_true, Erlang.erlang.«-/2_integers»]
        have e : ((d : Int) - 1) = ((d - 1 : Nat) : Int) := by omega
        rw [e]
        simp only [Lynx.Except.ok_bind, pow10_spec, Erlang.erlang.«</2_integers»]
        by_cases small : (m : Int) < 10 ^ (d - 1)
        · simp only [small, ↓reduceIte, Lynx.Term.«true»]
          have lt : nd m < d := by
            by_cases c : nd m < d
            · exact c
            · have := ipow_le (show d - 1 ≤ nd m - 1 by omega)
              rcases n3 with n3 | n3 <;> omega
          have := ih (d - 1 - nd m) (by split at hk <;> omega) (d - 1) (by omega) (by split <;> omega)
          simpa using this
        · simp only [small, ↓reduceIte, Lynx.Term.«false»]
          congr 2
          rw [nd_unique_int m d hd (by omega) (.inr (by omega))]
      · simp only [Erlang.erlang.«>/2_integers», show ¬ (1 : Int) < d by omega, ↓reduceIte,
          Lynx.Term.«false», Lynx.Except.andAlso_false, Lynx.Except.ok_bind]
        rw [nd_unique_int m d hd (by omega) (.inl (by omega))]
        rfl

theorem bit_length_pos (m : Nat) : ∃ b : Int, 1 ≤ b ∧ «bit_length/1» (.integer m) = .ok (.integer b) := by
  obtain ⟨bytes, ne, enc, -⟩ := Erlang.binary.encode_unsigned_bytes m
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, bytes = x :: xs := by
    cases bytes with
    | nil => exact absurd rfl ne
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [«bit_length/1»]
  simp only [enc, Lynx.Except.ok_bind, Lynx.Term.Bitstring.matchInteger_byte, Lynx.Term.Bitstring.extract_some]
  simp only [Lynx.Term.Bitstring.matchTail, Erlang.erlang.«bit_size/1», Nat.mod_one,
    beq_self_eq_true, show (1 ≤ 1 ∧ 1 ≤ 256) = True by decide, ↓reduceIte, Lynx.Except.ok_bind,
    Erlang.erlang.«>=/2_integers», Lynx.Except.guard_ok]
  generalize (Lynx.Term.Bitstring.bitSize { data := xs.toArray } 0) = s
  generalize (x.toNat : Int) = v
  by_cases h1 : 128 ≤ v
  · simp only [h1, ↓reduceIte, Lynx.Term.«true»]; exact ⟨_, by omega, rfl⟩
  by_cases h2 : 64 ≤ v
  · simp only [h1, h2, ↓reduceIte, Lynx.Term.«true», Lynx.Term.«false»]; exact ⟨_, by omega, rfl⟩
  by_cases h3 : 32 ≤ v
  · simp only [h1, h2, h3, ↓reduceIte, Lynx.Term.«true», Lynx.Term.«false»]; exact ⟨_, by omega, rfl⟩
  by_cases h4 : 16 ≤ v
  · simp only [h1, h2, h3, h4, ↓reduceIte, Lynx.Term.«true», Lynx.Term.«false»]; exact ⟨_, by omega, rfl⟩
  by_cases h5 : 8 ≤ v
  · simp only [h1, h2, h3, h4, h5, ↓reduceIte, Lynx.Term.«true», Lynx.Term.«false»]; exact ⟨_, by omega, rfl⟩
  by_cases h6 : 4 ≤ v
  · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Lynx.Term.«true», Lynx.Term.«false»]; exact ⟨_, by omega, rfl⟩
  by_cases h7 : 2 ≤ v
  · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Lynx.Term.«false»]; exact ⟨_, by omega, rfl⟩
  · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Lynx.Term.«false»]; exact ⟨_, by omega, rfl⟩

theorem idc1_spec (m : Nat) :
    «integer_decimal_digit_count/1» (.integer m) = .ok (.integer (nd m)) := by
  obtain ⟨b, hb, bl⟩ := bit_length_pos m
  rw [«integer_decimal_digit_count/1»]
  simp only [bl, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», Erlang.erlang.«*/2_integers»]
  rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide)]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»]
  have e : (b - 1) * 84732411018728 / 281474976710656 + 1 =
      (((b - 1) * 84732411018728 / 281474976710656 + 1).toNat : Int) := by omega
  rw [e]
  exact idc2_spec m _ _ (by omega) rfl

theorem nd_lit (c : Nat) (k : Int) (hk : 1 ≤ k) (hi : (c : Int) < 10 ^ k.toNat)
    (lo : k = 1 ∨ (10 : Int) ^ (k.toNat - 1) ≤ c) :
    (Except.ok (Term.integer k) : Except Exception Term) = .ok (.integer (nd c)) := by
  have := nd_unique_int c k.toNat (by omega) hi (by omega)
  rw [this]; congr 2; omega

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem ladder (m : Nat) :
    (m : Int) < 10 ∨
    ((10 : Int) ^ 1 ≤ m ∧ (m : Int) < 10 ^ 2) ∨
    ((10 : Int) ^ 2 ≤ m ∧ (m : Int) < 10 ^ 3) ∨
    ((10 : Int) ^ 3 ≤ m ∧ (m : Int) < 10 ^ 4) ∨
    ((10 : Int) ^ 4 ≤ m ∧ (m : Int) < 10 ^ 5) ∨
    ((10 : Int) ^ 5 ≤ m ∧ (m : Int) < 10 ^ 6) ∨
    ((10 : Int) ^ 6 ≤ m ∧ (m : Int) < 10 ^ 7) ∨
    ((10 : Int) ^ 7 ≤ m ∧ (m : Int) < 10 ^ 8) ∨
    ((10 : Int) ^ 8 ≤ m ∧ (m : Int) < 10 ^ 9) ∨
    ((10 : Int) ^ 9 ≤ m ∧ (m : Int) < 10 ^ 10) ∨
    ((10 : Int) ^ 10 ≤ m ∧ (m : Int) < 10 ^ 11) ∨
    ((10 : Int) ^ 11 ≤ m ∧ (m : Int) < 10 ^ 12) ∨
    ((10 : Int) ^ 12 ≤ m ∧ (m : Int) < 10 ^ 13) ∨
    ((10 : Int) ^ 13 ≤ m ∧ (m : Int) < 10 ^ 14) ∨
    ((10 : Int) ^ 14 ≤ m ∧ (m : Int) < 10 ^ 15) ∨
    ((10 : Int) ^ 15 ≤ m ∧ (m : Int) < 10 ^ 16) ∨
    ((10 : Int) ^ 16 ≤ m ∧ (m : Int) < 10 ^ 17) ∨
    ((10 : Int) ^ 17 ≤ m ∧ (m : Int) ≤ 576460752303423487) ∨
    (576460752303423487 < (m : Int) ∧ (m : Int) < 10 ^ 18) ∨
    (10 : Int) ^ 18 ≤ m := by
  simp only [Int.reducePow]; omega

theorem guard_ite {α : Type} (c : Prop) [Decidable c] (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (if c then Term.true else Term.false)) body next =
      if c then body () else next () := by
  by_cases h : c <;> simp [h]

theorem coef_length_spec (m : Nat) :
    «coef_length/1» (.integer m) = .ok (.integer (nd m)) := by
  rw [«coef_length/1»]
  simp only [Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers», guard_ite,
    Lynx.Except.ok_bind]
  rcases ladder m with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (try simp only [Int.reducePow] at h) <;>
    simp (disch := omega) only [ite_t, ite_f] <;>
    (try simp only [Lynx.Term.«true», Lynx.Term.«false», Lynx.Except.pure_eq_ok])
  all_goals first
    | exact idc1_spec m
    | (refine nd_lit m _ ?_ ?_ ?_ <;>
        (try simp only [Int.reduceToNat, Nat.reduceSub, Int.reducePow]) <;>
        first | omega | exact .inl trivial)

end DecimalLaws
