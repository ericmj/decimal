module

public import DecimalLaws.Law

@[expose] public section

/-!
`to_string/2` with `:raw` writes a finite decimal as `sgnB s ++ rbody c e`: the coefficient
digits, then `E` and the exponent unless it is zero. `parse/1` reads that back, which proves the
`parse_to_string_raw` law.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

/-- The text `do_to_string/2` writes for `:raw`, without the sign. -/
def rbody (c : Nat) (e : Int) : List UInt8 := dg c ++ (if e = 0 then [] else 69 :: itb e)

theorem check_raw_code (s : Int) (c : Nat) (e : Int) (hc : c < 10 ^ 34) (he : -6144 ≤ e ∧ e ≤ 6144) :
    Elixir.Decimal.«check_to_string_max_digits!/3» (dec s c e) (.atom "raw") (.integer 6178) =
      .ok (.atom "nil") := by
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  have L3 : (dg e.natAbs).length ≤ 4 := dg_len_le _ 4 (by decide) (by omega)
  simp [Elixir.Decimal.«check_to_string_max_digits!/3», Elixir.Decimal.«to_string_digit_count/2», dec,
    Term.getMapKeys, coef_length_code c hc]
  by_cases e0 : e = 0
  · simp (disch := omega) [e0, ite_f]
  · have : e.natAbs < 10 ^ 34 := by omega
    simp (disch := omega) [e0, ite_f, Elixir.Decimal.«integer_digit_count/1», Erlang.erlang.«abs/1»,
      coef_length_code _ this]

theorem do_to_string_raw_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (hc : c < 10 ^ 34) :
    Elixir.Decimal.«do_to_string/2» (dec s c e) (.atom "raw") = .ok (bin (sgnB s ++ rbody c e)) := by
  rw [Elixir.Decimal.«do_to_string/2».eq_def]
  simp [dec, Term.getMapKeys, integer_to_decimal_binary_code c hc]
  rcases hs with rfl | rfl <;> by_cases e0 : e = 0 <;>
    simp [rbody, sgnB, e0, integer_to_binary_int] <;> apply iolist_bin <;>
    simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, iodata_cons_raw,
      mk_append]

theorem to_string_raw_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (hc : c < 10 ^ 34)
    (he : -6144 ≤ e ∧ e ≤ 6144) :
    Elixir.Decimal.«to_string/2» (dec s c e) (.atom "raw") = .ok (bin (sgnB s ++ rbody c e)) := by
  have keys : Term.getMapKeys [.atom "__struct__"] (dec s c e) = [.atom "Elixir.Decimal"] := by
    simp [dec, Term.getMapKeys]
  simp [Elixir.Decimal.«to_string/2», keys, check_raw_code s c e hc he, do_to_string_raw_code s hs c e hc]

theorem parse_rbody (d : Dispatcher) (c : Nat) (e : Int) (hc : c < 10 ^ 34) (he : -6144 ≤ e ∧ e ≤ 6144) :
    Elixir.Decimal.«parse_unsign/2» d (bin (rbody c e)) limits = .ok (.tuple #[dec 1 c e, bin []]) := by
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  have dd := dg_digits c
  have vd := val_dg c
  by_cases e0 : e = 0
  · subst e0
    have := parse_unsign_code d (dg c) [] [] false 0 (dg_ne_nil c) dd (by simp) (by simp) (by simp; omega)
      (by simp) (by simpa using parse_exp_none 0 (by omega)) c (by simpa using vd.symm)
    simpa [rbody] using this
  have exl : (dg e.natAbs).length ≤ 4 := dg_len_le _ 4 (by decide) (by omega)
  have ve := val_dg e.natAbs
  have hx : Elixir.Decimal.«parse_exp/3» (bin (69 :: itb e)) (.integer 0) (.integer 6144) =
      .ok (.tuple #[.atom "ok", .integer e, bin []]) := by
    by_cases ng : e < 0
    · have := parse_exp_some true (dg e.natAbs) 0 (by omega) (dg_ne_nil _) (dg_digits _) exl
        (by simp [ve]; omega)
      have h2 : -((e.natAbs : Nat) : Int) = e := by omega
      rw [show ((0 : Nat) : Int) = 0 from rfl] at this
      simp only [↓reduceIte, Int.sub_zero, ve, h2] at this
      simpa [itb, ng] using this
    · have := parse_exp_plain (dg e.natAbs) (dg_ne_nil _) (dg_digits _) exl (by omega)
      have h2 : ((e.natAbs : Nat) : Int) = e := by omega
      rw [ve, h2] at this
      simpa [itb, ng] using this
  have := parse_unsign_code d (dg c) [] (69 :: itb e) false e (dg_ne_nil c) dd (by simp) (by simp)
    (by simp; omega) (Or.inr ⟨_, rfl⟩) (by simpa using hx) c (by simpa using vd.symm)
  simpa [rbody, e0] using this

theorem rbody_cons (c : Nat) (e : Int) : ∃ b r, rbody c e = b :: r ∧ isDig b := by
  obtain ⟨b, r, hds, hb⟩ := dg_head c
  exact ⟨b, r ++ (if e = 0 then [] else 69 :: itb e), by simp [rbody, hds], hb⟩

open Elixir.Decimal.StringLawsTest Elixir.DecimalLaws in
theorem parse_to_string_raw (x : Term) (requires : «parse_to_string_raw:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_to_string_raw:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  obtain ⟨s, c, e, rfl, hs, hc, he⟩ := req_facts x requires
  refine ⟨0, fun depth _ => ?_⟩
  have dm : «decimal/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (dec s c e) := rfl
  obtain ⟨b, r, hbr, hb⟩ := rbody_cons c e
  have hp := parse_rbody (Dispatcher.ofTable Erlang.program.fun_table depth) c e hc he
  rw [hbr] at hp
  simp only [Lynx.apply_eq, «parse_to_string_raw:ensures/1», dm, Lynx.Except.ok_bind,
    to_string_raw_code s hs c e hc he, hbr, parse_signed _ s hs c e b r hb hp]
  exact Erlang.erlang.«==/2_self» _

end DecimalLaws
