module

public import DecimalLaws.New

@[expose] public section

/-!
`new/1` on an integer builds the struct `newI` with exponent zero, which equals `dec` with the
fields in another order. `parse/1` reads the text of an integer below `10 ^ 34` back as that
decimal, and `cast/1` keeps an integer or a finite decimal exactly when its coefficient has at
most 34 digits and its exponent is at most 6144 in absolute value. `new/3` builds `dec` from its
fields. That proves the `new_integer_string`, `cast_integer`, `cast_decimal` and `new_fields` laws.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

/-- The struct `Decimal.new/1` builds from an integer, in its field order. -/
abbrev newI (s : Int) (c : Nat) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "exp", .integer 0), (.atom "sign", .integer s),
    (.atom "coef", .integer c)]

theorem new_integer (d : Dispatcher) (i : Int) : Elixir.Decimal.«new/1» d (.integer i) = .ok (newI (sgn i) i.natAbs) := by
  rw [Elixir.Decimal.«new/1»]
  simp only [Term.getMapKeys]
  by_cases h : i < 0 <;> simp [h, sgn, Erlang.erlang.«abs/1»]

theorem newI_eq_dec (s : Int) (c : Nat) : Erlang.erlang.«==/2» (newI s c) (dec s c 0) = .ok Term.true := by
  have h : Term.compare (Term.fuel (newI s c) (dec s c 0)) (newI s c) (dec s c 0) = .eq := by
    apply Term.map_compare_eq_of_lookup
    intro q
    by_cases q1 : q = .atom "__struct__"
    · subst q1; simp [Term.mapLookup]
    by_cases q2 : q = .atom "exp"
    · subst q2; simp [Term.mapLookup]
    by_cases q3 : q = .atom "sign"
    · subst q3; simp [Term.mapLookup]
    by_cases q4 : q = .atom "coef"
    · subst q4; simp [Term.mapLookup]
    simp [Term.mapLookup, q1, q2, q3, q4]
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, h]

theorem limits_max_digits : Term.getMapKeys [.atom "max_digits"] limits = [.integer 34] := by
  simp [limits, Term.getMapKeys]

theorem limits_max_exponent : Term.getMapKeys [.atom "max_exponent"] limits = [.integer 6144] := by
  simp [limits, Term.getMapKeys]

theorem ndig_le_iff (c : Nat) : ndig c ≤ 34 ↔ c < 10 ^ 34 := by
  constructor
  · intro h; exact Nat.lt_of_lt_of_le (ndig_lt c) (pow_mono _ _ h)
  · intro h; exact ndig_le_of_lt c 34 (by omega) h

theorem within_limits_code (m : Term) (c : Nat) (e : Int)
    (keys : Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "exp"] m =
      [.atom "Elixir.Decimal", .integer c, .integer e]) :
    Elixir.Decimal.«decimal_within_limits?/2» m limits =
      .ok (if c < 10 ^ 34 ∧ -6144 ≤ e ∧ e ≤ 6144 then Term.true else Term.false) := by
  have hn := ndig_le_iff c
  rw [Elixir.Decimal.«decimal_within_limits?/2»]
  simp only [keys, limits_max_digits, limits_max_exponent]
  simp [Elixir.Decimal.«decimal_digit_count/1», coef_length_nat,
    Elixir.Decimal.«exceeds_limit?/2», Elixir.Decimal.«within_exponent_limit?/2», Erlang.erlang.«abs/1»]
  by_cases big : (34 : Int) < ndig c
  · have : ¬ c < 10 ^ 34 := fun h => by have := hn.mpr h; omega
    simp [big, this]
  · have : c < 10 ^ 34 := hn.mp (by omega)
    by_cases he : -6144 ≤ e ∧ e ≤ 6144
    · have : (e.natAbs : Int) ≤ 6144 := by omega
      simp [this, he, big, ‹c < 10 ^ 34›]
    · have : ¬ (e.natAbs : Int) ≤ 6144 := by omega
      simp [this, he, big]

theorem limits_eq : Term.map [(.atom "max_digits", .integer 34), (.atom "max_exponent", .integer 6144)] = limits :=
  rfl

theorem newI_keys (s : Int) (c : Nat) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "exp"] (newI s c) =
      [.atom "Elixir.Decimal", .integer c, .integer 0] := by
  simp [Term.getMapKeys]

theorem dec_keys (s : Int) (c : Nat) (e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "exp"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer e] := by
  simp [Term.getMapKeys]

theorem cast_integer_code (d : Dispatcher) (i : Int) :
    Elixir.Decimal.«cast/1» d (.integer i) =
      .ok (if i.natAbs < 10 ^ 34 then .tuple #[.atom "ok", newI (sgn i) i.natAbs] else .atom "error") := by
  rw [Elixir.Decimal.«cast/1».eq_def]
  by_cases small : -1000000000 < i ∧ i < 1000000000
  · simp [small, new_integer]
    omega
  · have big : ¬ -1000000000 < i ∨ ¬ i < 1000000000 := by omega
    have w := within_limits_code (newI (sgn i) i.natAbs) i.natAbs 0 (newI_keys _ _)
    rcases big with big | big <;>
    · simp only [Elixir.Decimal.«cast_with_limits/2», limits_eq]
      simp [big, new_integer]
      rw [w]
      by_cases hc : i.natAbs < 10 ^ 34 <;> simp [hc]

theorem cast_dec_code (d : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    Elixir.Decimal.«cast/1» d (dec s c e) =
      .ok (if c < 10 ^ 34 ∧ -6144 ≤ e ∧ e ≤ 6144 then .tuple #[.atom "ok", dec s c e] else .atom "error") := by
  rw [Elixir.Decimal.«cast/1».eq_def]
  have w := within_limits_code (dec s c e) c e (dec_keys s c e)
  simp only [Elixir.Decimal.«cast_with_limits/2», limits_eq]
  simp [Erlang.erlang.«is_integer/1», Term.getMapKeys]
  rw [w]
  by_cases hc : c < 10 ^ 34 ∧ -6144 ≤ e ∧ e ≤ 6144 <;> simp [hc]

/-- `parse/1` reads the text of an integer below `10 ^ 34` as the decimal with exponent zero. -/
theorem parse_integer_text (d : Dispatcher) (i : Int) (hi : i.natAbs < 10 ^ 34) :
    Elixir.Decimal.«parse/1» d (bin (itb i)) = .ok (.tuple #[dec (sgn i) i.natAbs 0, bin []]) := by
  obtain ⟨b, r, hbr, hb⟩ := dg_head i.natAbs
  have hp := parse_nbody d i.natAbs 0 hi (by omega)
  have hn : nbody i.natAbs 0 = dg i.natAbs := by simp [nbody]
  rw [hn, hbr] at hp
  have hs : sgn i = 1 ∨ sgn i = -1 := by unfold sgn; split <;> simp
  have := parse_signed d (sgn i) hs i.natAbs 0 b r hb hp
  have ht : itb i = sgnB (sgn i) ++ b :: r := by
    rw [← hbr]; unfold itb sgnB sgn; by_cases h : i < 0 <;> simp [h]
  rw [ht]; exact this

open Elixir.Decimal.StringLawsTest in
theorem new_integer_string (x : Term) (requires : «new_integer_string:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «new_integer_string:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  simp only [«new_integer_string:requires/1», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨h1, h2⟩ := requires
  obtain ⟨i, rfl⟩ := is_integer_spec h1
  have hi : i.natAbs < 10 ^ 34 := by simp [Erlang.erlang.«abs/1»] at h2; omega
  refine ⟨0, fun depth _ => ?_⟩
  have hp := parse_integer_text (Dispatcher.ofTable Erlang.program.fun_table depth) i hi
  simp only [Lynx.apply_eq, «new_integer_string:ensures/1», Lynx.Except.ok_bind, integer_to_binary_int,
    new_bin _ _ _ hp, new_integer]
  rw [Erlang.erlang.«==/2_comm»]
  exact newI_eq_dec _ _

open Elixir.Decimal.StringLawsTest in
theorem cast_integer (x : Term) (requires : «cast_integer:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «cast_integer:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  obtain ⟨i, rfl⟩ := is_integer_spec requires
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «cast_integer:ensures/1», Lynx.Except.ok_bind, cast_integer_code, new_integer]
  by_cases hc : i.natAbs < 10 ^ 34
  · have hc' : (i.natAbs : Int) < 10000000000000000000000000000000000 := by omega
    simp [hc, hc', Erlang.erlang.«abs/1»]
  · have hc' : ¬ (i.natAbs : Int) < 10000000000000000000000000000000000 := by omega
    simp [hc, hc', Erlang.erlang.«abs/1»]

open Elixir.Decimal.StringLawsTest in
theorem cast_decimal (x : Term) (requires : «cast_decimal:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «cast_decimal:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  obtain ⟨s, c, e, hs, rfl⟩ := finite_spec requires
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «cast_decimal:ensures/1», Lynx.Except.ok_bind, decimal_tuple, cast_dec_code]
  by_cases hc : c < 10 ^ 34 ∧ -6144 ≤ e ∧ e ≤ 6144
  · have h1 : (c : Int) < 10000000000000000000000000000000000 := by omega
    have h2 : (e.natAbs : Int) ≤ 6144 := by omega
    simp [hc, h1, h2, Erlang.erlang.«abs/1», Erlang.erlang.«element/2»]
  · by_cases h1 : (c : Int) < 10000000000000000000000000000000000
    · have h2 : ¬ (e.natAbs : Int) ≤ 6144 := by omega
      simp [hc, h1, h2, Erlang.erlang.«abs/1», Erlang.erlang.«element/2»]
    · simp [hc, h1, Erlang.erlang.«abs/1», Erlang.erlang.«element/2»]

/-- `new/3` builds `dec` from a sign, a natural coefficient and an integer exponent. -/
theorem new_fields_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) :
    Elixir.Decimal.«new/3» (.integer s) (.integer c) (.integer e) = .ok (dec s c e) := by
  rcases hs with rfl | rfl <;> simp [Elixir.Decimal.«new/3», Term.isMember]

open Elixir.Decimal.StringLawsTest in
theorem new_fields (x : Term) (requires : «new_fields:requires/1» x = .ok Term.true) :
    «new_fields:ensures/1» x = .ok Term.true := by
  obtain ⟨s, c, e, hs, rfl⟩ := finite_spec requires
  simp only [«new_fields:ensures/1», Erlang.erlang.«element/2»]
  simp [new_fields_code s hs c e, decimal_tuple]

end DecimalLaws
