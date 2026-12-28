module

public import DecimalLaws.Normal
public import DecimalLaws.Trailing

@[expose] public section

/-!
`to_string/2` with `:normal` writes a finite decimal with a positive exponent as its coefficient
digits followed by `exp` zeros, which `parse/1` reads back with the same sign and value, through the
well-formed path or the trailing zeros path. Zero is written without those zeros, as its text with
exponent 0. That proves the `parse_to_string_normal_value` law.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem check_normal_pos_code (s : Int) (c : Nat) (e : Int) (hc : c < 10 ^ 34) (he : 0 < e ∧ e ≤ 6144) :
    Elixir.Decimal.«check_to_string_max_digits!/3» (dec s c e) (.atom "normal") (.integer 6179) =
      .ok (.atom "nil") := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  simp [Elixir.Decimal.«check_to_string_max_digits!/3», Elixir.Decimal.«to_string_digit_count/2»,
    Term.getMapKeys, coef_length_code c]
  by_cases c0 : c = 0 <;> simp (disch := omega) [c0, ite_t, ite_f, Elixir.Decimal.«normal_digit_count/2»]

theorem do_to_string_normal_pos_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (hc : c < 10 ^ 34)
    (pos : 0 < c) (he : 0 < e ∧ e ≤ 6144) :
    Elixir.Decimal.«do_to_string/2» (dec s c e) (.atom "normal") =
      .ok (bin (sgnB s ++ dg c ++ List.replicate e.toNat 48)) := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  rw [Elixir.Decimal.«do_to_string/2».eq_def]
  simp [Term.getMapKeys, integer_to_decimal_binary_code c hc, byte_size_bin]
  rcases hs with rfl | rfl
  all_goals
    simp only [sgnB]
    simp (disch := omega) [show c ≠ 0 by omega, ite_t, zeroes_code]
    apply iolist_bin
    simp [Term.list, iodata_cons_int, iodata_nil, iodata_cons_bin, iodata_cons_cons]
    apply ByteArray.ext
    simp [ByteArray.data_append]

theorem do_to_string_normal_zero_code (s : Int) (hs : s = 1 ∨ s = -1) (e : Int) (he : 0 < e) :
    Elixir.Decimal.«do_to_string/2» (dec s (0 : Nat) e) (.atom "normal") = .ok (bin (sgnB s ++ nbody 0 0)) := by
  have hd := integer_to_decimal_binary_code 0 (by decide)
  rw [Int.natCast_zero] at hd
  rw [Elixir.Decimal.«do_to_string/2».eq_def]
  simp [Term.getMapKeys, hd, byte_size_bin]
  rcases hs with rfl | rfl
  all_goals
    simp only [sgnB, nbody]
    simp (disch := omega) [ite_t]
    apply iolist_bin
    simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons] <;>
      (apply ByteArray.ext; simp [ByteArray.data_append])

theorem to_string_normal_zero_code (s : Int) (hs : s = 1 ∨ s = -1) (e : Int) (he : 0 < e ∧ e ≤ 6144) :
    Elixir.Decimal.«to_string/2» (dec s (0 : Nat) e) (.atom "normal") = .ok (bin (sgnB s ++ nbody 0 0)) := by
  have keys : Term.getMapKeys [.atom "__struct__"] (dec s (0 : Nat) e) = [.atom "Elixir.Decimal"] := by
    simp [Term.getMapKeys]
  simp only [Elixir.Decimal.«to_string/2», keys, check_normal_pos_code s 0 e (by decide) he,
    do_to_string_normal_zero_code s hs e he.1]
  simp

theorem to_string_normal_pos_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (hc : c < 10 ^ 34)
    (pos : 0 < c) (he : 0 < e ∧ e ≤ 6144) :
    Elixir.Decimal.«to_string/2» (dec s c e) (.atom "normal") =
      .ok (bin (sgnB s ++ dg c ++ List.replicate e.toNat 48)) := by
  have keys : Term.getMapKeys [.atom "__struct__"] (dec s c e) = [.atom "Elixir.Decimal"] := by
    simp [Term.getMapKeys]
  simp [Elixir.Decimal.«to_string/2», keys, check_normal_pos_code s c e hc he,
    do_to_string_normal_pos_code s hs c e hc pos he]

theorem value_compare_eq (s c1 e1 c2 e2 : Int)
    (h : s * c1 * 10 ^ (e1 - min e1 e2).toNat = s * c2 * 10 ^ (e2 - min e1 e2).toNat) :
    Elixir.DecimalLaws.«value_compare/2» (dec s c1 e1) (dec s c2 e2) = .ok (.atom "eq") := by
  have p1 := test_pow10 (e1 - min e1 e2).toNat
  have p2 := test_pow10 (e2 - min e1 e2).toNat
  rw [Int.toNat_of_nonneg (by omega)] at p1 p2
  simp [Elixir.DecimalLaws.«value_compare/2», Term.getMapKeys, min_int, p1, p2, Elixir.DecimalLaws.«integer_compare/2»,
    h]

open Elixir.Decimal.StringLawsTest in
theorem same_value_code (s c1 e1 c e : Int)
    (h : Elixir.DecimalLaws.«value_compare/2» (dec s c1 e1) (dec s c e) = .ok (.atom "eq")) :
    «same_value?/2» (.tuple #[dec s c1 e1, bin []]) (.tuple #[.integer s, .integer c, .integer e]) = .ok Term.true := by
  simp [«same_value?/2», Term.getMapKeys, decimal_tuple, h, bin]

theorem pow_shift (a z0 E t m : Nat) (htz : t ≤ z0 + E) (hmt : m ≤ t) (hmE : m ≤ E) :
    a * 10 ^ (z0 + E - t) * 10 ^ (t - m) = a * 10 ^ z0 * 10 ^ (E - m) := by
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
  congr 2
  omega

/-- `parse/1` reads the `:normal` text of a decimal with a positive exponent back as a decimal of the
same sign and value. -/
theorem parse_normal_pos (depth : Nat) (s : Int) (hs : s = 1 ∨ s = -1) (c E : Nat) (hc : c < 10 ^ 34)
    (hE : 0 < E ∧ E ≤ 6144) :
    ∃ c1 e1 : Int, Elixir.Decimal.«parse/1» (Dispatcher.ofTable Erlang.program.fun_table depth)
        (bin (sgnB s ++ dg c ++ List.replicate E 48)) = .ok (.tuple #[dec s c1 e1, bin []]) ∧
      s * c1 * 10 ^ (e1 - min e1 E).toNat = s * c * 10 ^ ((E : Int) - min e1 E).toNat := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  have hS : sgnB s = [] ∨ sgnB s = [43] ∨ sgnB s = [45] := by rcases hs with rfl | rfl <;> simp [sgnB]
  have hsg : (if sgnB s = [45] then -1 else 1) = s := by rcases hs with rfl | rfl <;> simp [sgnB]
  have dI : ∀ x ∈ dg c ++ List.replicate E 48, isDig x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact dg_digits c x h
    · rw [List.eq_of_mem_replicate h]; simp [isDig]
  have tx : sgnB s ++ (dg c ++ List.replicate E 48) ++ (if false then [46] else []) ++ [] ++ [] ++ [] =
      sgnB s ++ dg c ++ List.replicate E 48 := by simp
  by_cases small : (dg c ++ List.replicate E 48 ++ []).length - lzc (dg c ++ List.replicate E 48 ++ []) ≤ 34
  · have hp := parse_text (Dispatcher.ofTable Erlang.program.fun_table depth) (sgnB s) (dg c ++ List.replicate E 48)
      [] [] [] false (.atom "nil") 0 Expo.none hS dI (by simp) (by simp) (by simp [dg_ne_nil]) (by simp) small
    rw [tx] at hp
    simp only [parseResult, hsg, List.append_nil, val_rep, val_dg] at hp
    refine ⟨c * 10 ^ E, 0, ?_, ?_⟩
    · rw [hp]; simp
    · have m : min (0 : Int) E = 0 := by omega
      simp [m, Int.mul_assoc]
  · have pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · exfalso; subst h
        have l := lzc_replicate (E + 1) []
        simp only [List.append_nil, lzc, Nat.add_zero] at l
        simp only [List.append_nil, dg_zero] at small
        rw [show [(48 : UInt8)] ++ List.replicate E 48 = List.replicate (E + 1) 48 by
          simp [List.replicate_succ]] at small
        rw [l] at small
        simp at small
      · exact h
    obtain ⟨Q, b, z0, hd, hb⟩ := tz_split (dg c) (by rw [lzc_dg c pos]; omega)
    have db : isDig b := dg_digits c b (by rw [hd]; simp)
    have dQ : ∀ x ∈ Q, isDig x := fun x hx => dg_digits c x (by rw [hd]; simp [hx])
    have hI : dg c ++ List.replicate E 48 = Q ++ [b] ++ List.replicate (z0 + E) 48 := by
      rw [hd, List.append_assoc (Q ++ [b]), List.replicate_append_replicate]
    have ll := lzc_last Q b hb
    have lzP : lzc (Q ++ [b]) = 0 := by
      have := lzc_append_of_lt (Q ++ [b]) (List.replicate z0 48) (by simp; omega)
      rw [← hd, lzc_dg c pos] at this
      omega
    have lenP : (Q ++ [b]).length + z0 = (dg c).length := by rw [hd]; simp; omega
    have vc : c = val (Q ++ [b]) * 10 ^ z0 := by rw [← val_rep, ← hd, val_dg]
    have hp := parse_text_tz depth (sgnB s) hS Q b hb db dQ (z0 + E) false Expo.none [] (by simp) _ hI
      (by simp only [List.append_nil] at small; omega)
    rw [tx] at hp
    rw [hp, hsg]
    unfold tzRes
    have t1 : min (z0 + E) 6144 ≤ z0 + E := by omega
    have c1 : ((((Q ++ [b]).length - lzc (Q ++ [b]) + (z0 + E) : Nat) : Int) - 34 ≤ 6144 ∧
        (((Q ++ [b]).length - lzc (Q ++ [b]) + (z0 + E) : Nat) : Int) - (min (z0 + E) 6144 : Nat) ≤ 34 ∧
        -6144 ≤ (0 : Int) + (min (z0 + E) 6144 : Nat) ∧ (0 : Int) + (min (z0 + E) 6144 : Nat) ≤ 6144) := by
      omega
    rw [ite_t c1]
    refine ⟨_, _, rfl, ?_⟩
    generalize min (z0 + E) 6144 = t at *
    have mt : min ((0 : Int) + (t : Int)) (E : Int) = ((min t E : Nat) : Int) := by omega
    rw [mt, show ((0 : Int) + (t : Int) - ((min t E : Nat) : Int)).toNat = t - min t E by omega,
      show ((E : Int) - ((min t E : Nat) : Int)).toNat = E - min t E by omega, vc]
    have := pow_shift (val (Q ++ [b])) z0 E t (min t E) t1 (by omega) (by omega)
    have h2 : ((val (Q ++ [b]) * 10 ^ (z0 + E - t) * 10 ^ (t - min t E) : Nat) : Int) =
        ((val (Q ++ [b]) * 10 ^ z0 * 10 ^ (E - min t E) : Nat) : Int) := by rw [this]
    push_cast at h2 ⊢
    rw [Int.mul_assoc s, Int.mul_assoc s, h2]

open Elixir.Decimal.StringLawsTest in
theorem req_normal_value_facts (x : Term) (h : «parse_to_string_normal_value:requires/1» x = .ok Term.true) :
    ∃ (s : Int) (c E : Nat), x = .tuple #[.integer s, .integer c, .integer E] ∧ (s = 1 ∨ s = -1) ∧
      c < 10 ^ 34 ∧ 0 < E ∧ E ≤ 6144 := by
  simp only [«parse_to_string_normal_value:requires/1», Term.«true», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨⟨hf, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨s, c, e, hs, rfl⟩ := finite_spec hf
  simp [Erlang.erlang.«element/2»] at h2 h3 h4
  obtain ⟨E, rfl⟩ : ∃ E : Nat, e = E := ⟨e.toNat, by omega⟩
  exact ⟨s, c, E, rfl, hs, by omega, by omega, by omega⟩

open Elixir.Decimal.StringLawsTest in
theorem parse_to_string_normal_value (x : Term)
    (requires : «parse_to_string_normal_value:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_to_string_normal_value:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  obtain ⟨s, c, E, rfl, hs, hc, hE⟩ := req_normal_value_facts x requires
  refine ⟨0, fun depth _ => ?_⟩
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · obtain ⟨b, r, hbr, hb⟩ := nbody_cons 0 0
    have hp := parse_nbody (Dispatcher.ofTable Erlang.program.fun_table depth) 0 0 (by decide) (by omega)
    rw [hbr] at hp
    have ts := to_string_normal_zero_code s hs E (by omega)
    rw [hbr] at ts
    simp only [Lynx.apply_eq, «parse_to_string_normal_value:ensures/1», decimal_tuple, Lynx.Except.ok_bind, ts,
      parse_signed _ s hs 0 0 b r hb hp]
    exact same_value_code s 0 0 0 E (value_compare_eq s 0 0 0 E (by simp))
  obtain ⟨c1, e1, hp, hv⟩ := parse_normal_pos depth s hs c E hc hE
  have ts := to_string_normal_pos_code s hs c E hc pos (by omega)
  simp only [Int.toNat_natCast] at ts
  simp only [Lynx.apply_eq, «parse_to_string_normal_value:ensures/1», decimal_tuple, Lynx.Except.ok_bind, ts, hp]
  exact same_value_code s c1 e1 c E (value_compare_eq s c1 e1 c E hv)

end DecimalLaws
