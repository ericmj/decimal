module

public import Lynx
public import Elixir.Decimal.RangeLawsTest
public import Elixir.DecimalLaws
public import DecimalLaws.RangeFit
public import DecimalLaws.RangeModel
public import DecimalLaws.RangeAddStands

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The test helpers for a context with any precision, rounding mode and exponent
limits compute the model: `round_off_in/4` is `qL` (`round_off_in_spec`), as
`compare_half/2` and `increment?/4` decide `incL` on a nonzero remainder,
`overflow_to_infinity?/2` is `ovInf`, and `fit_in/2` gives `fitVA` with the
flags `fitFA` (`fit_in_spec`). `mult_expected_in/3` and `add_expected_in/3`
are `fit_in/2` of the exact product and sum, and a context `context?/1`
accepts is a tuple of a precision, a rounding mode and the exponent limits
(`context_spec`).
-/

namespace DecimalLaws

open Elixir.Decimal.RangeLawsTest

/-- The atom `compare_half/2` returns for the remainder `r` of the unit `u`. -/
def halfA (r u : Nat) : String := if 2 * r < u then "lt" else if u < 2 * r then "gt" else "eq"

theorem compare_half_spec (r u : Nat) :
    «compare_half/2» (.integer r) (.integer u) = .ok (.atom (halfA r u)) := by
  rw [«compare_half/2».eq_def]
  simp only [Erlang.erlang.«*/2_integers», Lynx.Except.ok_bind, cmp_lt, cmp_gt, Lynx.Except.tryWith_ok]
  unfold halfA
  by_cases h1 : 2 * r < u
  · have h1' : (2 : Int) * r < u := by omega
    simp [h1, h1', Lynx.Except.guard_ok]
  · have h1' : ¬ (2 : Int) * r < u := by omega
    by_cases h2 : u < 2 * r
    · have h2' : (u : Int) < 2 * r := by omega
      simp [h1, h1', h2, h2', Lynx.Except.guard_ok]
    · have h2' : ¬ (u : Int) < 2 * r := by omega
      simp [h1, h1', h2, h2', Lynx.Except.guard_ok]

theorem increment_in_spec (m : Mode) (s : Int) (kept r u : Nat) (hr : 0 < r) :
    «increment?/4» (.atom m.name) (.integer s) (.integer kept) (.atom (halfA r u)) =
      .ok (boolT (incL m s kept r u)) := by
  unfold halfA
  cases m <;> simp only [Mode.name] <;> rw [«increment?/4»] <;>
    simp only [incL, cmp_eq, eq_atoms, ne_atoms, pure_bool, orElse_bool, andAlso_bool, rem2_nat,
      Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok] <;>
    first
    | (simp [boolT, hr]; done)
    | (apply boolT_ok_congr
       by_cases h1 : 2 * r < u <;> by_cases h2 : u < 2 * r <;> simp [h1, h2, hr] <;> omega)

theorem round_off_in_spec (m : Mode) (s : Int) (c d : Nat) :
    «round_off_in/4» (.integer s) (.integer c) (.integer d) (.atom m.name) = .ok (.integer (qL m s c d)) := by
  rw [«round_off_in/4».eq_def]
  by_cases d0 : d = 0
  · subst d0; simp [qL_zero]
  · have pd := pow10_posA d
    have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
    split
    · rename_i h; simp at h; omega
    · simp only [test_pow10, e10, div_nat c (10 ^ d) (by omega), rem_nat c (10 ^ d) (by omega), Lynx.Except.ok_bind,
        cmp_ne]
      unfold qL
      by_cases z : c % 10 ^ d = 0
      · have z' : ((c % 10 ^ d : Nat) : Int) = 0 := by omega
        simp only [z', decide_true, Bool.not_true, boolT_false, Lynx.Except.andAlso_false]
        rw [z, incL_zero _ _ _ _ (by omega)]
        simp [Term.isMember, atom_equalExact, Lynx.Except.guard_ok]
      · have z' : ¬ ((c % 10 ^ d : Nat) : Int) = 0 := by omega
        simp only [z', decide_false, Bool.not_false, boolT_true, Lynx.Except.andAlso_true, compare_half_spec,
          Lynx.Except.ok_bind, increment_in_spec m s _ _ _ (Nat.pos_of_ne_zero z), guard_member_bool]
        by_cases i : incL m s (c / 10 ^ d) (c % 10 ^ d) (10 ^ d) = true
        · simp [i, Erlang.erlang.«+/2_integers»]
        · simp [i]

theorem overflow_in_spec (m : Mode) (s : Int) :
    «overflow_to_infinity?/2» (.atom m.name) (.integer s) = .ok (boolT (ovInf m s)) := by
  cases m <;> simp only [Mode.name] <;> rw [«overflow_to_infinity?/2»] <;> simp [ovInf, cmp_eq, boolT]

theorem mult_expected_in_spec (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (ctx : Term) :
    Elixir.Decimal.RangeLawsTest.«mult_expected_in/3» (.tuple #[.integer s1, .integer c1, .integer e1])
        (.tuple #[.integer s2, .integer c2, .integer e2]) ctx =
      Elixir.Decimal.RangeLawsTest.«fit_in/2» (.tuple #[.integer (s1 * s2), .integer (c1 * c2 : Nat), .integer (e1 + e2)]) ctx := by
  simp [«mult_expected_in/3»]

theorem mode_spec {mode : Term}
    (h : mode.isMember [Term.atom "down", Term.atom "half_up", Term.atom "half_even", Term.atom "ceiling",
      Term.atom "floor", Term.atom "half_down", Term.atom "up"] = Term.true) :
    ∃ m : Mode, mode = .atom m.name := by
  cases mode <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
    Term.Compare.compareStep] at h
  rename_i a
  simp only [Term.atom.injEq]
  by_cases h1 : a = "down"
  · subst h1; exact ⟨.down, rfl⟩
  by_cases h2 : a = "half_up"
  · subst h2; exact ⟨.half_up, rfl⟩
  by_cases h3 : a = "half_even"
  · subst h3; exact ⟨.half_even, rfl⟩
  by_cases h4 : a = "ceiling"
  · subst h4; exact ⟨.ceiling, rfl⟩
  by_cases h5 : a = "floor"
  · subst h5; exact ⟨.floor, rfl⟩
  by_cases h6 : a = "half_down"
  · subst h6; exact ⟨.half_down, rfl⟩
  have h7 := h h1 h2 h3 h4 h5 h6
  subst h7; exact ⟨.up, rfl⟩

theorem context_spec {ctx : Term} (h : Elixir.Decimal.RangeLawsTest.«context?/1» ctx = .ok Term.true) :
    ∃ (P : Nat) (m : Mode) (emax emin : Int), 1 ≤ P ∧ emin ≤ 0 ∧ 0 ≤ emax ∧
      ctx = .tuple #[.integer P, .atom m.name, .integer emax, .integer emin] := by
  rw [«context?/1».eq_def] at h
  split at h
  · simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hp, hp1⟩, hm⟩, hx⟩, hx0⟩, hn⟩, hn0⟩ := h
    obtain ⟨p, rfl⟩ := is_integer_spec hp
    obtain ⟨x, rfl⟩ := is_integer_spec hx
    obtain ⟨n, rfl⟩ := is_integer_spec hn
    obtain ⟨m, rfl⟩ := mode_spec (by simpa using hm)
    simp only [cmp_ge, cmp_le] at hp1 hx0 hn0
    have h1 : 1 ≤ p := by by_cases q : 1 ≤ p
                          · exact q
                          · simp [q, boolT] at hp1
    have h2 : 0 ≤ x := by by_cases q : 0 ≤ x
                          · exact q
                          · simp [q, boolT] at hx0
    have h3 : n ≤ 0 := by by_cases q : n ≤ 0
                          · exact q
                          · simp [q, boolT] at hn0
    exact ⟨p.toNat, m, x, n, by omega, h3, h2, by simp; omega⟩
  · simp [Term.true] at h

theorem rndL_code (P : Nat) (m : Mode) (s : Int) (X : Nat) (e : Int) (hP : 1 ≤ P) :
    rndL P m s X e = if qL m s X (ndig X - P) = 10 ^ P then (s, 10 ^ (P - 1), e + (ndig X - P : Nat) + 1)
      else (s, qL m s X (ndig X - P), e + (ndig X - P : Nat)) := by
  by_cases big : P < ndig X
  · have hq : rndL P m s X e = if qL m s X (ndig X - P) = 10 ^ P then
        (s, qL m s X (ndig X - P) / 10, e + (ndig X - P : Nat) + 1)
        else (s, qL m s X (ndig X - P), e + (ndig X - P : Nat)) := by
      unfold rndL qL; rw [ite_t big]
    rw [hq]
    by_cases t : qL m s X (ndig X - P) = 10 ^ P
    · rw [ite_t t, ite_t t, t]
      obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega), Nat.add_sub_cancel]
    · rw [ite_f t, ite_f t]
  · have d0 : ndig X - P = 0 := by omega
    unfold rndL
    rw [ite_f big, d0, qL_zero]
    have lt := ndig_lt X
    have le : 10 ^ ndig X ≤ 10 ^ P := Nat.pow_le_pow_right (by omega) (by omega)
    rw [ite_f (by omega)]
    simp

theorem le_not_lt (a b : Int) : decide (a ≤ b) = !decide (b < a) := by
  by_cases h : b < a <;> simp [h] <;> omega

theorem fit_in_spec (P : Nat) (m : Mode) (emax emin s : Int) (X : Nat) (e : Int) (hP : 1 ≤ P) :
    Elixir.Decimal.RangeLawsTest.«fit_in/2» (.tuple #[.integer s, .integer X, .integer e])
      (.tuple #[.integer P, .atom m.name, .integer emax, .integer emin]) =
      .ok (.tuple #[fitVA P m emax emin s X e, atoms (fitFA P m emax emin s X e)]) := by
  rw [«fit_in/2».eq_def]
  by_cases X0 : X = 0
  · subst X0
    simp only [fitVA, fitFA, ite_true, Int.natCast_zero, Int.ofNat_zero, cmp_gt, cmp_lt, Lynx.Except.ok_bind,
      Erlang.erlang.«-/2_integers», Erlang.erlang.«+/2_integers»]
    by_cases h1 : emax < e
    · simp [h1]
    · by_cases h2 : e < emin - P + 1
      · simp [h1, h2]
      · simp [h1, h2]
  · split
    · rename_i h _
      simp only [Term.tuple.injEq, List.toArray, Array.mk.injEq, List.cons.injEq] at h
      obtain ⟨-, h, -⟩ := h
      simp at h; omega
    · rename_i _ h1 h2
      simp only [Term.tuple.injEq, List.toArray, Array.mk.injEq, List.cons.injEq] at h1 h2
      obtain ⟨rfl, rfl, rfl, -⟩ := h1
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h2
      simp only [fit_digits, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
        cmp_lt]
      by_cases sub : e + ndig X - 1 < emin
      · have hdrop : max (emin - P + 1 - e) 0 = ((tdA P emin e : Nat) : Int) := by unfold tdA; omega
        simp only [sub, decide_true, boolT_true, max_int, hdrop, round_off_in_spec, cmp_eq, fit_inexact,
          guard_bool_ne, cmp_gt, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»]
        simp only [fitVA, fitFA, X0, sub, ite_false, ite_true, atoms, List.map_cons, List.map_nil]
        by_cases k0 : qL m s X (tdA P emin e) = 0
        · have k0' : ((qL m s X (tdA P emin e) : Nat) : Int) = 0 := by omega
          simp only [k0', decide_true, boolT_true, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
          simp only [k0, ite_true]
          rfl
        · have k0' : ¬ ((qL m s X (tdA P emin e) : Nat) : Int) = 0 := by omega
          simp only [k0', decide_false, boolT_false, k0, ite_false]
          by_cases ix : X % 10 ^ tdA P emin e = 0
          · simp only [ix, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
            by_cases d0 : 0 < tdA P emin e
            · have d0' : (0 : Int) < tdA P emin e := by omega
              simp only [d0, d0', decide_true, boolT_true, ite_true, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
              rfl
            · have d0' : ¬ (0 : Int) < tdA P emin e := by omega
              simp only [d0, d0', decide_false, boolT_false, ite_false, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
              rfl
          · simp only [ix, ne_eq, not_false_eq_true, decide_true, ite_true, Lynx.Except.pure_eq_ok,
              Lynx.Except.ok_bind]
            rfl
      · have hdrop : max ((ndig X : Int) - P) 0 = ((ndig X - P : Nat) : Int) := by omega
        simp only [sub, decide_false, boolT_false, max_int, hdrop, round_off_in_spec, test_pow10, cmp_eq,
          Lynx.Except.ok_bind]
        simp only [fitVA, fitFA, X0, sub, ite_false]
        unfold adjL
        rw [rndL_code P m s X e hP]
        have e0 : ((0 : Int) < ((ndig X - P : Nat) : Int)) ↔ P < ndig X := by omega
        by_cases t : qL m s X (ndig X - P) = 10 ^ P
        · have t' : ((qL m s X (ndig X - P) : Nat) : Int) = (10 : Int) ^ P := by rw [t]; push_cast; rfl
          have p1 : (P : Int) - 1 = ((P - 1 : Nat) : Int) := by omega
          have e1 : (10 : Int) ^ (P - 1) = ((10 ^ (P - 1) : Nat) : Int) := by push_cast; rfl
          simp only [t', ite_true, decide_true, boolT_true, Erlang.erlang.«-/2_integers», p1, test_pow10, e1,
            Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», Lynx.Except.pure_eq_ok, fit_inexact, guard_bool_ne,
            cmp_gt, fit_digits, cmp_le, le_not_lt, overflow_in_spec, e0]
          simp only [t, ite_true]
          by_cases ix : X % 10 ^ (ndig X - P) = 0 <;> by_cases d0 : P < ndig X <;>
            by_cases ov : emax < e + ((ndig X - P : Nat) : Int) + 1 + ((ndig (10 ^ (P - 1)) : Nat) : Int) - 1 <;>
            by_cases oi : ovInf m s = true <;>
            simp only [ix, d0, ov, oi, ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
              Bool.false_eq_true, Bool.not_true, Bool.not_false, ite_false, ite_true, boolT_true, boolT_false,
              Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, ovV] <;>
            rfl
        · have t' : ¬ ((qL m s X (ndig X - P) : Nat) : Int) = (10 : Int) ^ P := by
            intro h; apply t; exact_mod_cast h
          simp only [t, t', ite_false, decide_false, boolT_false, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»,
            Erlang.erlang.«-/2_integers»,
            Lynx.Except.pure_eq_ok, fit_inexact, guard_bool_ne, cmp_gt, fit_digits, cmp_le, le_not_lt,
            overflow_in_spec, e0]
          by_cases ix : X % 10 ^ (ndig X - P) = 0 <;> by_cases d0 : P < ndig X <;>
            by_cases ov : emax < e + ((ndig X - P : Nat) : Int) + ((ndig (qL m s X (ndig X - P)) : Nat) : Int) - 1 <;>
            by_cases oi : ovInf m s = true <;>
            simp only [ix, d0, ov, oi, ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
              Bool.false_eq_true, Bool.not_true, Bool.not_false, ite_false, ite_true, boolT_true, boolT_false,
              Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, ovV] <;>
            rfl
    · rename_i h; exact absurd (h _ _ _ _ _ _ _ rfl rfl) id

theorem name_floor (m : Mode) : decide (m.name = "floor") = decide (m = .floor) := by
  cases m <;> rfl

theorem add_expected_in_spec (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (P : Nat) (m : Mode) (emax emin : Int) :
    Elixir.Decimal.RangeLawsTest.«add_expected_in/3» (.tuple #[.integer s1, .integer c1, .integer e1])
        (.tuple #[.integer s2, .integer c2, .integer e2]) (.tuple #[.integer P, .atom m.name, .integer emax, .integer emin]) =
      Elixir.Decimal.RangeLawsTest.«fit_in/2» (.tuple #[.integer (addSignP m s1 s2 (exactXP s1 c1 e1 s2 c2 e2)),
          .integer (exactXP s1 c1 e1 s2 c2 e2).natAbs, .integer (min e1 e2)])
        (.tuple #[.integer P, .atom m.name, .integer emax, .integer emin]) := by
  rw [«add_expected_in/3»]
  have p1 : e1 - min e1 e2 = (((e1 - min e1 e2).toNat : Nat) : Int) := by omega
  have p2 : e2 - min e1 e2 = (((e2 - min e1 e2).toNat : Nat) : Int) := by omega
  simp only [min_int, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
  rw [p1, p2, test_pow10, test_pow10]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers»]
  unfold exactXP addSignP
  generalize s1 * c1 * 10 ^ (e1 - min e1 e2).toNat + s2 * c2 * 10 ^ (e2 - min e1 e2).toNat = v
  split
  · rename_i heq; simp at heq; subst heq
    simp only [cmp_eq, cmp_ne, eq_atoms, name_floor, andAlso_bool, orElse_bool, Lynx.Except.ok_bind]
    by_cases b : s1 = -1 ∧ s2 = -1
    · obtain ⟨rfl, rfl⟩ := b
      simp
    · by_cases f : s1 ≠ s2 ∧ m = .floor
      · have k : (decide (s1 = -1) && decide (s2 = -1) || !decide (s1 = s2) && decide (m = Mode.floor)) = true := by
          simp [f.1, f.2]
        simp [k, b, f]
      · have k : (decide (s1 = -1) && decide (s2 = -1) || !decide (s1 = s2) && decide (m = Mode.floor)) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
            decide_eq_true_eq]
          constructor
          · omega
          · by_cases e : s1 = s2
            · exact Or.inl e
            · exact Or.inr (fun h => f ⟨e, h⟩)
        simp [k, b, f]
  · rename_i hne
    have v0 : v ≠ 0 := fun h => hne (by rw [h])
    simp only [Lynx.Except.guard_ok, cmp_lt]
    by_cases n : v < 0
    · simp [n]
      have a : -v = (v.natAbs : Int) := by omega
      rw [a, ite_f (by omega)]
    · simp [n, show 0 < v by omega]
      have a : v = (v.natAbs : Int) := by omega
      rw [← a]

end DecimalLaws
