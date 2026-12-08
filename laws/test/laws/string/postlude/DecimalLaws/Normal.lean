module

public import DecimalLaws.Law

@[expose] public section

/-!
`to_string/2` with `:normal` writes a finite decimal with a non-positive exponent as
`sgnB s ++ nbody c e`, which `parse/1` reads back. That proves the `parse_to_string_normal` law.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem check_normal_code (s : Int) (c : Nat) (e : Int) (hc : c < 10 ^ 34) (he : -6144 ≤ e ∧ e ≤ 0) :
    Elixir.Decimal.«check_to_string_max_digits!/3» (dec s c e) (.atom "normal") (.integer 6178) =
      .ok (.atom "nil") := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  simp [Elixir.Decimal.«check_to_string_max_digits!/3», Elixir.Decimal.«to_string_digit_count/2», dec,
    Term.getMapKeys, coef_length_code c hc]
  by_cases e0 : e = 0 <;> by_cases d0 : 0 < (dg c).length + e <;> (try omega) <;>
    simp (disch := omega) [ite_t, ite_f, Elixir.Decimal.«normal_digit_count/2»]

-- The cases share one simp set, and each case uses only part of it.
set_option linter.unusedSimpArgs false in
theorem do_to_string_normal_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (hc : c < 10 ^ 34)
    (he : -6144 ≤ e ∧ e ≤ 0) :
    Elixir.Decimal.«do_to_string/2» (dec s c e) (.atom "normal") = .ok (bin (sgnB s ++ nbody c e)) := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  rw [Elixir.Decimal.«do_to_string/2».eq_def]
  simp [dec, Term.getMapKeys, integer_to_decimal_binary_code c hc, byte_size_bin]
  have hl := dg_digits c
  rcases hs with rfl | rfl
  all_goals
    simp only [sgnB, nbody]
    by_cases e0 : e = 0
    · simp (disch := omega) [e0, ite_t, ite_f, zeroes_code]
      apply iolist_bin
      simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, mk_append]
    by_cases zs : (dg c).length ≤ e.natAbs
    · have k : (-((dg c).length + e)).toNat = e.natAbs - (dg c).length := by omega
      simp (disch := omega) [e0, zs, ite_t, ite_f, zeroes_code]
      apply iolist_bin
      simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, iodata_cons_raw,
        mk_append, k]
      apply ByteArray.ext
      simp [ByteArray.data_append]
    · have k1 : (((dg c).length : Int) + e).toNat = (dg c).length - e.natAbs := by omega
      have k2 : (((dg c).length : Int) - ((dg c).length + e)).toNat = e.natAbs := by omega
      simp (disch := omega) [e0, zs, ite_t, ite_f, binary_part_int]
      apply iolist_bin
      simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, iodata_cons_raw,
        mk_append, k1, k2]
      apply List.take_of_length_le
      simp; omega

theorem to_string_normal_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (hc : c < 10 ^ 34)
    (he : -6144 ≤ e ∧ e ≤ 0) :
    Elixir.Decimal.«to_string/2» (dec s c e) (.atom "normal") = .ok (bin (sgnB s ++ nbody c e)) := by
  have keys : Term.getMapKeys [.atom "__struct__"] (dec s c e) = [.atom "Elixir.Decimal"] := by
    simp [dec, Term.getMapKeys]
  simp [Elixir.Decimal.«to_string/2», keys, check_normal_code s c e hc he, do_to_string_normal_code s hs c e hc he]

open Elixir.Decimal.StringLawsTest Elixir.DecimalLaws in
theorem req_normal_facts (x : Term) (h : «parse_to_string_normal:requires/1» x = .ok Term.true) :
    ∃ (s : Int) (c : Nat) (e : Int), x = .tuple #[.integer s, .integer c, .integer e] ∧ (s = 1 ∨ s = -1) ∧
      c < 10 ^ 34 ∧ -6144 ≤ e ∧ e ≤ 0 := by
  simp only [«parse_to_string_normal:requires/1», Term.«true», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨⟨hf, h2⟩, h3⟩, h4⟩ := h
  rw [«finite?/1».eq_def] at hf
  split at hf
  · rename_i s c e
    simp only [Lynx.Except.andAlso_eq_true] at hf
    obtain ⟨⟨⟨hs, hci⟩, hc0⟩, hei⟩ := hf
    cases c <;> simp at hci
    cases e <;> simp at hei
    rename_i c e
    simp at hs hc0
    simp [Erlang.erlang.«element/2»] at h2 h3 h4
    have hs' : s = .integer 1 ∨ s = .integer (-1) := by
      by_cases h : s = .integer 1
      · exact Or.inl h
      · exact Or.inr (hs h)
    have tc : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg hc0
    rcases hs' with rfl | rfl
    · exact ⟨1, c.toNat, e, by rw [tc], by simp, by omega, by omega, by omega⟩
    · exact ⟨-1, c.toNat, e, by rw [tc], by simp, by omega, by omega, by omega⟩
  · simp at hf

open Elixir.Decimal.StringLawsTest Elixir.DecimalLaws in
theorem parse_to_string_normal (x : Term) (requires : «parse_to_string_normal:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_to_string_normal:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  obtain ⟨s, c, e, rfl, hs, hc, he⟩ := req_normal_facts x requires
  refine ⟨0, fun depth _ => ?_⟩
  have dm : «decimal/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (dec s c e) := rfl
  obtain ⟨b, r, hbr, hb⟩ := nbody_cons c e
  have hp := parse_nbody (Dispatcher.ofTable Erlang.program.fun_table depth) c e hc he
  rw [hbr] at hp
  simp only [Lynx.apply_eq, «parse_to_string_normal:ensures/1», dm, Lynx.Except.ok_bind,
    to_string_normal_code s hs c e hc he, hbr, parse_signed _ s hs c e b r hb hp]
  exact Erlang.erlang.«==/2_self» _

end DecimalLaws
