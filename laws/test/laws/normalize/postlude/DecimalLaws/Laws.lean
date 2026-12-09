module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.NormalizeLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Context1
public import DecimalLaws.Strip
public import DecimalLaws.Representable
public import DecimalLaws.Pow10
public import DecimalLaws.Rounded

@[expose] public section

open Lynx

/-!
The laws of `normalize/1`, `negate/1`, `abs/1` and `apply_context/1`.
`normalize/1` strips the trailing zeros of the coefficient, runs `context/1` on
the result and strips the trailing zeros of what that returns
(`normalize_code`). A stripped representable value passes `context/1`
unchanged (`normalize_writes`), as `negate/1`, `abs/1` and `apply_context/1`
pass theirs. A longer coefficient rounds to `rounded/1` of the input, as
stripping zeros before rounding doesn't change the rounded value once its own
zeros are stripped (`normalize_rnd`). Two nonzero decimals have the same normal
form exactly when they have the same value (`strip_eq_iff`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem update_coef (v s c e : Int) :
    Erlang.maps.«update/3» (.atom "coef") (.integer v) (dec s c e) = .ok (dec s v e) := rfl

theorem update_exp (v s c e : Int) :
    Erlang.maps.«update/3» (.atom "exp") (.integer v) (dec s c e) = .ok (dec s c v) := rfl

/-- `strip_rounded/1` strips the trailing zeros of a finite decimal. -/
theorem strip_rounded_dec (s : Int) (c : Nat) (e : Int) :
    «strip_rounded/1» (dec s c e) = .ok (dec s (strip c e).1 (strip c e).2) := by
  unfold «strip_rounded/1»
  dl_maps
  by_cases r : c % 10 = 0
  · have r' : (c : Int) % 10 = 0 := by omega
    simp [r', strip_code, update_coef, update_exp]
  · have r' : ¬ (c : Int) % 10 = 0 := by omega
    simp [r', strip_self c e r]

theorem strip_strip (c : Nat) (e : Int) : strip (strip c e).1 (strip c e).2 = strip c e := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · rw [show strip 0 e = (0, 0) by simp [strip]]
    simp [strip]
  · obtain ⟨-, -, -, hr, -⟩ := strip_spec c e pos
    exact strip_self _ _ hr

theorem normalize_zero (disp : Dispatcher) (s e : Int) :
    Writes («normalize/1» disp (dec s 0 e)) (dec s 0 0) := by
  unfold «normalize/1»
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», ite_true, Term.true, Result.ofExcept_ok, rok_bind]
  exact writes_ok _

/-- `normalize/1` of a nonzero decimal runs `context/1` on it with its trailing
zeros stripped and strips the trailing zeros of the result. -/
theorem normalize_code (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) (pos : 0 < c) (s' : Int) (q : Nat)
    (e' : Int) (h : Writes («context/1» disp (dec s (strip c e).1 (strip c e).2)) (dec s' q e')) :
    Writes («normalize/1» disp (dec s c e)) (dec s' (strip q e').1 (strip q e').2) := by
  unfold «normalize/1»
  dl_maps
  have nz : ¬ ((c : Int) = 0) := by omega
  simp only [Erlang.erlang.«==/2_integers», nz, ite_false, Term.false, Result.ofExcept_ok, rok_bind,
    Erlang.erlang.«rem/2_nonneg» (c : Int) 10 (by omega) (by decide), Erlang.erlang.«/=/2_integers»]
  by_cases r : c % 10 = 0
  · have r' : (c : Int) % 10 = 0 := by omega
    simp only [r', ite_true, Result.ofExcept_ok, rok_bind, strip_code, Result.pure_eq_ok]
    apply writes_bind h
    simp only [strip_rounded_dec, Result.ofExcept_ok]
    exact writes_ok _
  · have r' : ¬ (c : Int) % 10 = 0 := by omega
    simp only [r', ite_false, Term.true]
    rw [strip_self c e r] at h
    apply writes_bind h
    simp only [strip_rounded_dec, Result.ofExcept_ok]
    exact writes_ok _

theorem strip_bounds (c : Nat) (e : Int) (lt : c < 10 ^ 34) (lo : -6176 ≤ e)
    (hi : e + ndig c - 1 ≤ 6144) :
    (strip c e).1 < 10 ^ 34 ∧ -6176 ≤ (strip c e).2 ∧
      (strip c e).2 + ndig (strip c e).1 - 1 ≤ 6144 ∧
      strip (strip c e).1 (strip c e).2 = strip c e := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · have : strip 0 e = (0, 0) := by simp [strip]
    rw [this]
    have : ndig 0 = 1 := by simp [ndig]
    simp [this, strip]
  · obtain ⟨k, hc, he, hr, hp⟩ := strip_spec c e pos
    have hk := ndig_mul (strip c e).1 k hp
    rw [← hc] at hk
    have le : (strip c e).1 ≤ c := by
      have h1 : 1 ≤ 10 ^ k := Nat.pow_pos (by omega)
      calc (strip c e).1 = (strip c e).1 * 1 := (Nat.mul_one _).symm
        _ ≤ (strip c e).1 * 10 ^ k := Nat.mul_le_mul_left _ h1
        _ = c := hc.symm
    exact ⟨by omega, by omega, by omega, strip_strip c e⟩

theorem normalize_writes (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e + ndig c - 1 ≤ 6144) :
    Writes («normalize/1» disp (dec s c e)) (dec s (strip c e).1 (strip c e).2) := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · rw [show strip 0 e = (0, 0) by simp [strip]]
    exact normalize_zero disp s e
  obtain ⟨lt', lo', hi', -⟩ := strip_bounds c e lt lo hi
  have := normalize_code disp s c e pos s _ _
    (context1_exact disp s _ _ (ndig_le_of_lt _ 34 (by omega) lt') lo' hi')
  rwa [strip_strip] at this

open Elixir.DecimalLaws in
theorem integer_compare_self (n : Int) : «integer_compare/2» (.integer n) (.integer n) = .ok (.atom "eq") := by
  unfold «integer_compare/2»
  simp [Erlang.erlang.«</2_integers», Erlang.erlang.«>/2_integers»]

open Elixir.DecimalLaws in
theorem value_compare_eq (s : Int) (c1 : Nat) (e1 : Int) (c2 : Nat) (e2 : Int) (a b : Nat)
    (ha : e1 - min e1 e2 = a) (hb : e2 - min e1 e2 = b) (heq : (c1 : Int) * 10 ^ a = c2 * 10 ^ b) :
    «value_compare/2» (dec s c1 e1) (dec s c2 e2) = .ok (.atom "eq") := by
  unfold «value_compare/2»
  dl_maps
  simp only [min_int, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», ha, hb, test_pow10,
    Except.ok_bind]
  have : s * (c1 : Int) * 10 ^ a = s * c2 * 10 ^ b := by rw [Int.mul_assoc, heq, ← Int.mul_assoc]
  rw [this, integer_compare_self]

theorem value_compare_norm (s : Int) (c : Nat) (e : Int) :
    Elixir.DecimalLaws.«value_compare/2» (dec s (strip c e).1 (strip c e).2) (dec s c e) = .ok (.atom "eq") := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · rw [show strip 0 e = (0, 0) by simp [strip]]
    exact value_compare_eq s 0 0 0 e (0 - min 0 e).toNat (e - min 0 e).toNat (by omega) (by omega)
      (by simp)
  · obtain ⟨k, hc, he, -, -⟩ := strip_spec c e pos
    apply value_compare_eq s _ _ c e k 0 (by rw [he]; omega) (by rw [he]; omega)
    conv => rhs; rw [hc]
    simp [Int.natCast_mul, Int.natCast_pow]

open Elixir.Decimal.NormalizeLawsTest in
theorem canonical_norm (s : Int) (c : Nat) (e : Int) :
    «canonical?/2» (dec s (strip c e).1 (strip c e).2) (.integer s) = .ok (.atom "true") := by
  unfold «canonical?/2»
  dl_maps
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · rw [show strip 0 e = (0, 0) by simp [strip]]
    simp
  · obtain ⟨k, -, -, hr, hp⟩ := strip_spec c e pos
    have hr' : ¬ (((strip c e).1 : Nat) : Int) % 10 = 0 := by omega
    simp [hr']

theorem element_tuple (s : Int) (c : Nat) (e : Int) :
    Erlang.erlang.«element/2» (.integer 1) (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.integer s) := rfl

open Elixir.Decimal.NormalizeLawsTest in
theorem normalize_value (x : Term)
    (requires : «normalize_value:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_value:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, -, lt, lo, hi, rfl⟩ := representable_spec requires
  have hd := ndig_le_of_lt c 34 (by omega) lt
  refine ⟨0, fun depth _ => ?_⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «normalize_value:ensures/1», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind (normalize_writes _ s c e lt lo (by omega))
  simp only [Result.ofExcept_ok, rok_bind, value_compare_norm, Erlang.erlang.«==/2_self», Term.true]
  exact writes_ok _

open Elixir.Decimal.NormalizeLawsTest in
theorem normalize_canonical (x : Term)
    (requires : «normalize_canonical:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_canonical:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, -, lt, lo, hi, rfl⟩ := representable_spec requires
  have hd := ndig_le_of_lt c 34 (by omega) lt
  refine ⟨0, fun depth _ => ?_⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «normalize_canonical:ensures/1», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind (normalize_writes _ s c e lt lo (by omega))
  simp only [Result.ofExcept_ok, rok_bind, element_tuple, canonical_norm, Term.true]
  exact writes_ok _

open Elixir.Decimal.NormalizeLawsTest in
theorem normalize_idempotent (x : Term)
    (requires : «normalize_idempotent:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_idempotent:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, -, lt, lo, hi, rfl⟩ := representable_spec requires
  have hd := ndig_le_of_lt c 34 (by omega) lt
  obtain ⟨lt', lo', hi', fix⟩ := strip_bounds c e lt lo (by omega)
  refine ⟨0, fun depth _ => ?_⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «normalize_idempotent:ensures/1», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind (normalize_writes _ s c e lt lo (by omega))
  apply writes_bind (normalize_writes _ s _ _ lt' lo' hi')
  apply writes_bind (normalize_writes _ s c e lt lo (by omega))
  rw [fix]
  simp only [Result.ofExcept_ok, Erlang.erlang.«==/2_self», Term.true]
  exact writes_ok _

theorem update_sign (v s : Int) (c : Nat) (e : Int) :
    Erlang.maps.«update/3» (.atom "sign") (.integer v) (dec s c e) = .ok (dec v c e) := rfl

/-- `negate/1` takes one level of the call depth, as Lean can't show its
recursion through `decimal/1` terminates, and runs `context/1` on the struct
with its sign flipped. -/
theorem negate_dec (disp d : Dispatcher) (h : disp.inner = some d) (s : Int) (c : Nat) (e : Int) :
    Elixir.Decimal.«negate/1» disp (dec s c e) = Elixir.Decimal.«context/1» d (dec (-s) c e) := by
  cases disp
  subst h
  unfold Elixir.Decimal.«negate/1»
  dl_maps
  simp only [Erlang.erlang.«-/1_integer», Result.ofExcept_ok, rok_bind, is_map_dec, Term.true, rguard_true, update_sign]

theorem abs_dec (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    Elixir.Decimal.«abs/1» disp (dec s c e) = Elixir.Decimal.«context/1» disp (dec 1 c e) := by
  unfold Elixir.Decimal.«abs/1»
  dl_maps
  simp only [Result.ofExcept_ok, rok_bind, is_map_dec, Term.true, rguard_true, update_sign]

open Elixir.Decimal.NormalizeLawsTest in
theorem negated_tuple (s : Int) (c : Nat) (e : Int) :
    «negated/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer (-s), .integer c, .integer e]) := rfl

open Elixir.Decimal.NormalizeLawsTest in
theorem absolute_tuple (s : Int) (c : Nat) (e : Int) :
    «absolute/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer 1, .integer c, .integer e]) := rfl

open Elixir.Decimal.NormalizeLawsTest in
theorem negate_representable (x : Term)
    (requires : «negate_representable:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «negate_representable:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, -, lt, lo, hi, rfl⟩ := representable_spec requires
  have hd := ndig_le_of_lt c 34 (by omega) lt
  refine ⟨1, fun depth hdep => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «negate_representable:ensures/1», decimal_tuple, ofExcept_ok_bind]
  rw [negate_dec (Dispatcher.ofTable Erlang.program.fun_table (d + 1))
    (Dispatcher.ofTable Erlang.program.fun_table d) rfl]
  apply writes_bind (context1_rep _ (-s) c e lt lo hi)
  simp only [Result.ofExcept_ok, rok_bind, negated_tuple, decimal_tuple, Erlang.erlang.«==/2_self», Term.true]
  exact writes_ok _

open Elixir.Decimal.NormalizeLawsTest in
theorem abs_representable (x : Term)
    (requires : «abs_representable:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «abs_representable:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, -, lt, lo, hi, rfl⟩ := representable_spec requires
  have hd := ndig_le_of_lt c 34 (by omega) lt
  refine ⟨0, fun depth _ => ?_⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «abs_representable:ensures/1», decimal_tuple, ofExcept_ok_bind]
  rw [abs_dec]
  apply writes_bind (context1_rep _ 1 c e lt lo hi)
  simp only [Result.ofExcept_ok, rok_bind, absolute_tuple, decimal_tuple, Erlang.erlang.«==/2_self», Term.true]
  exact writes_ok _

theorem key_coef_exp : compare "coef" "exp" = .lt := by decide
theorem key_sign_coef : compare "sign" "coef" = .gt := by decide
theorem key_sign_exp : compare "sign" "exp" = .gt := by decide
theorem key_struct_coef : compare "__struct__" "coef" = .lt := by decide

/-- Two decimals with integer fields are equal terms exactly when their
fields are. -/
theorem eq_dec (s1 c1 e1 s2 c2 e2 : Int) :
    Erlang.erlang.«==/2» (dec s1 c1 e1) (dec s2 c2 e2) =
      .ok (boolT (decide (s1 = s2 ∧ c1 = c2 ∧ e1 = e2))) := by
  simp only [Erlang.erlang.«==/2», Term.equal_eq_decide, boolT]
  rw [Term.compare_step]
  simp [Term.Compare.compareStep, Term.Compare.mapView, Term.Compare.mapViewInsert,
    Term.Compare.compareMapViews, Term.Compare.compareOn, compareLex, List.compareLex, key_coef_exp,
    key_sign_coef, key_sign_exp, key_struct_coef]
  rcases hc : compare c1 c2 <;> rcases he : compare e1 e2 <;> rcases hs : compare s1 s2 <;>
    simp only [Int.compare_eq_lt, Int.compare_eq_gt, Std.compare_eq_iff_eq] at hc he hs <;> simp <;> omega

open Elixir.DecimalLaws in
theorem integer_compare_int (u v : Int) :
    «integer_compare/2» (.integer u) (.integer v) =
      .ok (.atom (if u < v then "lt" else if v < u then "gt" else "eq")) := by
  unfold «integer_compare/2»
  by_cases h1 : u < v
  · simp [h1]
  · by_cases h2 : v < u <;> simp [h1, h2]

theorem ord_eq_iff (u v : Int) : (if u < v then "lt" else if v < u then "gt" else "eq") = "eq" ↔ u = v := by
  by_cases h1 : u < v
  · simp [h1]; omega
  · by_cases h2 : v < u <;> simp [h1, h2] <;> omega

open Elixir.DecimalLaws in
/-- `value_compare/2` compares the integer values of two decimals aligned at
the smaller exponent. -/
theorem value_compare_dec (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    «value_compare/2» (dec s1 c1 e1) (dec s2 c2 e2) =
      «integer_compare/2» (.integer (s1 * c1 * 10 ^ (e1 - min e1 e2).toNat))
        (.integer (s2 * c2 * 10 ^ (e2 - min e1 e2).toNat)) := by
  unfold «value_compare/2»
  dl_maps
  have ha : e1 - min e1 e2 = ((e1 - min e1 e2).toNat : Int) := by omega
  have hb : e2 - min e1 e2 = ((e2 - min e1 e2).toNat : Int) := by omega
  simp only [min_int, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Except.ok_bind]
  rw [ha, test_pow10, hb, test_pow10]
  simp only [Except.ok_bind, Erlang.erlang.«*/2_integers», Int.toNat_natCast]

/-- Two nonzero decimals have the same value exactly when they have the same
sign and the same coefficient and exponent once their trailing zeros are
stripped. -/
theorem strip_eq_iff (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (c1 c2 : Nat)
    (p1 : 0 < c1) (p2 : 0 < c2) (e1 e2 : Int) :
    (s1 = s2 ∧ ((strip c1 e1).1 : Int) = (strip c2 e2).1 ∧ (strip c1 e1).2 = (strip c2 e2).2) ↔
      s1 * c1 * 10 ^ (e1 - min e1 e2).toNat = s2 * c2 * 10 ^ (e2 - min e1 e2).toNat := by
  generalize ha : (e1 - min e1 e2).toNat = a
  generalize hb : (e2 - min e1 e2).toNat = b
  have h1 : strip (c1 * 10 ^ a) (min e1 e2) = strip c1 e1 := by
    rw [strip_mul _ p1]; congr 1; omega
  have h2 : strip (c2 * 10 ^ b) (min e1 e2) = strip c2 e2 := by
    rw [strip_mul _ p2]; congr 1; omega
  have q1 : 0 < (c1 : Int) * 10 ^ a := Int.mul_pos (by omega) (Int.pow_pos (by decide))
  have q2 : 0 < (c2 : Int) * 10 ^ b := Int.mul_pos (by omega) (Int.pow_pos (by decide))
  constructor
  · rintro ⟨rfl, hq, hf⟩
    obtain ⟨k1, hc1, hf1, -, -⟩ := strip_spec c1 e1 p1
    obtain ⟨k2, hc2, hf2, -, -⟩ := strip_spec c2 e2 p2
    have hq' : (strip c1 e1).1 = (strip c2 e2).1 := by omega
    have hk : k1 + a = k2 + b := by omega
    have : c1 * 10 ^ a = c2 * 10 ^ b := by
      rw [hc1, hc2, hq', Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, hk]
    rw [Int.mul_assoc, Int.mul_assoc]
    congr 1
    exact_mod_cast this
  · intro h
    have same : s1 = s2 ∧ (c1 : Int) * 10 ^ a = c2 * 10 ^ b := by
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
        simp only [Int.one_mul, Int.neg_mul, Int.one_mul] at h <;> omega
    obtain ⟨rfl, hv⟩ := same
    have hv' : c1 * 10 ^ a = c2 * 10 ^ b := by exact_mod_cast hv
    rw [← h1, ← h2, hv']
    exact ⟨rfl, rfl, rfl⟩

theorem element2_tuple (s c e : Int) :
    Erlang.erlang.«element/2» (.integer 2) (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.integer c) := rfl

open Elixir.Decimal.NormalizeLawsTest in
theorem normalize_unique (x y : Term)
    (requires : «normalize_unique:requires/2» x y = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_unique:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«normalize_unique:requires/2», Term.true, Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨rx, ry⟩, nx⟩, ny⟩ := requires
  obtain ⟨s1, c1, e1, hs1, lt1, lo1, hi1, rfl⟩ := representable_spec rx
  obtain ⟨s2, c2, e2, hs2, lt2, lo2, hi2, rfl⟩ := representable_spec ry
  simp only [element2_tuple, Except.ok_bind, Erlang.erlang.«/=/2_integers»] at nx ny
  have p1 : 0 < c1 := by
    rcases Nat.eq_zero_or_pos c1 with h | h
    · subst h; simp [Term.false] at nx
    · exact h
  have p2 : 0 < c2 := by
    rcases Nat.eq_zero_or_pos c2 with h | h
    · subst h; simp [Term.false] at ny
    · exact h
  have hd1 := ndig_le_of_lt c1 34 (by omega) lt1
  have hd2 := ndig_le_of_lt c2 34 (by omega) lt2
  refine ⟨0, fun depth _ => ?_⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «normalize_unique:ensures/2», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind (normalize_writes _ s1 c1 e1 lt1 lo1 (by omega))
  apply writes_bind (normalize_writes _ s2 c2 e2 lt2 lo2 (by omega))
  simp only [eq_dec, Result.ofExcept_ok, rok_bind, value_compare_dec,
    integer_compare_int, eq_atoms]
  have hb : decide (s1 = s2 ∧ ((strip c1 e1).1 : Int) = (strip c2 e2).1 ∧ (strip c1 e1).2 = (strip c2 e2).2) =
      decide ((if s1 * c1 * 10 ^ (e1 - min e1 e2).toNat < s2 * c2 * 10 ^ (e2 - min e1 e2).toNat then "lt"
        else if s2 * c2 * 10 ^ (e2 - min e1 e2).toNat < s1 * c1 * 10 ^ (e1 - min e1 e2).toNat then "gt"
        else "eq") = "eq") :=
    decide_eq_decide.mpr ((strip_eq_iff s1 s2 hs1 hs2 c1 c2 p1 p2 e1 e2).trans (ord_eq_iff _ _).symm)
  rw [hb, Erlang.erlang.«==/2_self»]
  exact writes_ok _

theorem apply_context_dec (disp : Dispatcher) (s c e : Int) :
    «apply_context/1» disp (dec s c e) = «context/1» disp (dec s c e) := by
  unfold «apply_context/1»
  dl_maps

open Elixir.Decimal.NormalizeLawsTest in
theorem apply_context_representable (x : Term)
    (requires : «apply_context_representable:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «apply_context_representable:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, -, lt, lo, hi, rfl⟩ := representable_spec requires
  refine ⟨0, fun depth _ => ?_⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «apply_context_representable:ensures/1», decimal_tuple, ofExcept_ok_bind]
  rw [apply_context_dec]
  apply writes_bind (context1_rep _ s c e lt lo hi)
  simp only [Result.ofExcept_ok, Erlang.erlang.«==/2_self», Term.true]
  exact writes_ok _

theorem rnd_sign (s : Int) (c : Nat) (e : Int) : (rnd s c e).1 = s := by
  unfold rnd rndAt
  split
  · split <;> rfl
  · rfl

/-- Rounding a coefficient of at most 34 digits with `m` zeros appended gives
the same decimal once trailing zeros are stripped. -/
theorem rnd_strip_mul (s : Int) (A m : Nat) (e : Int) (A1 : 1 ≤ A) (hA : ndig A ≤ 34) :
    strip (rnd s (A * 10 ^ m) e).2.1 (rnd s (A * 10 ^ m) e).2.2 = strip A (e + m) := by
  have nX : ndig (A * 10 ^ m) = ndig A + m := ndig_mul A m A1
  by_cases big : 34 < ndig A + m
  · obtain ⟨d, hd⟩ : ∃ d, ndig A + m - 34 = d := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, m = j + d := ⟨m - d, by omega⟩
    have pd := pow_pos10 d
    have hq : rq (A * 10 ^ m) d = A * 10 ^ j := by
      unfold rq
      rw [hj, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_div_cancel _ pd, Nat.mul_mod_left]
      have : ¬ 10 ^ d ≤ 2 * 0 := by omega
      simp [this]
    have nB : ndig (A * 10 ^ j) = 34 := by rw [ndig_mul A j A1]; omega
    have ne : A * 10 ^ j ≠ 10 ^ 34 := by
      have := ndig_lt (A * 10 ^ j)
      rw [nB] at this
      omega
    unfold rnd rndAt
    rw [nX, ite_t big, hd, hq, ite_f ne]
    simp only
    rw [strip_mul _ A1]
    congr 1
    omega
  · unfold rnd
    rw [nX, ite_f big]
    simp only
    rw [strip_mul _ A1]

/-- `normalize/1` returns `rounded/1` of a finite decimal with its trailing
zeros stripped when the rounded exponent is within the representable range. -/
theorem normalize_rnd (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : (rnd s c e).2.1 < 10 ^ 34) (lo : -6176 ≤ (rnd s c e).2.2) (hi : (rnd s c e).2.2 ≤ 6111) :
    Writes («normalize/1» disp (dec s c e))
      (dec s (strip (rnd s c e).2.1 (rnd s c e).2.2).1 (strip (rnd s c e).2.1 (rnd s c e).2.2).2) := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · have r0 : rnd s 0 e = (s, 0, e) := by
      unfold rnd
      have : ndig 0 = 1 := by simp [ndig]
      rw [this]
      rfl
    rw [r0, show strip 0 e = (0, 0) by simp [strip]]
    exact normalize_zero disp s e
  obtain ⟨k, hc, he, hr, hp⟩ := strip_spec c e pos
  by_cases small : ndig (strip c e).1 ≤ 34
  · have key := rnd_strip_mul s (strip c e).1 k e hp small
    rw [← hc, ← he, strip_strip] at key
    obtain ⟨-, lo', hi', -⟩ := strip_bounds _ _ lt lo
      (by have := ndig_le_of_lt _ 34 (by omega) lt; omega)
    rw [key] at lo' hi'
    have := normalize_code disp s c e pos s _ _ (context1_exact disp s _ _ small lo' hi')
    rwa [strip_strip, ← key] at this
  · have key := rnd_tail s (strip c e).1 k 0 (strip c e).2 hp (by omega) (pow_pos10 k) (fun h => absurd rfl h)
    rw [Nat.add_zero, ← hc, show (strip c e).2 - k = e by omega] at key
    rw [key] at lo hi ⊢
    have hw := context1_writes4 disp _ _ (fun G =>
      ctx4_rounded disp s (strip c e).1 (strip c e).2 false (by omega) (fun h => by cases h) lo hi G)
    have := normalize_code disp s c e pos _ _ _ hw
    rwa [rnd_sign] at this

open Elixir.Decimal.NormalizeLawsTest in
theorem stripped_tuple (s : Int) (c : Nat) (e : Int) :
    «stripped/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer s, .integer (strip c e).1, .integer (strip c e).2]) := by
  induction c using Nat.strongRecOn generalizing e with
  | ind c ih =>
    rw [«stripped/1».eq_def]
    rcases Nat.eq_zero_or_pos c with rfl | pos
    · simp [strip]
    · have nz : c ≠ 0 := by omega
      by_cases h10 : c % 10 = 0
      · have h10' : (c : Int) % 10 = 0 := by omega
        have hdiv : (c : Int) / 10 = ((c / 10 : Nat) : Int) := by omega
        simp [h10', nz]
        rw [hdiv, ih (c / 10) (by omega), strip_step c e nz h10]
      · have h10' : ¬ (c : Int) % 10 = 0 := by omega
        simp [h10', nz]
        rw [strip_self c e h10]
        exact ⟨rfl, rfl⟩

/-- The rounding `rnd s c e` of a finite decimal whose `rounded/1` is normal is
representable. -/
theorem normal_rnd {s : Int} {c : Nat} {e : Int}
    (h : (Elixir.DecimalLaws.«rounded/1» (.tuple #[.integer s, .integer c, .integer e]) >>=
      Elixir.DecimalLaws.«normal?/1») = .ok Term.true) :
    (rnd s c e).2.1 < 10 ^ 34 ∧ -6176 ≤ (rnd s c e).2.2 ∧ (rnd s c e).2.2 ≤ 6111 := by
  rw [rounded_spec, Lynx.Except.ok_bind] at h
  obtain ⟨_, q, e', -, lt, lo, hi, -, he⟩ := normal_spec h
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true,
    Int.natCast_inj] at he
  obtain ⟨-, rfl, rfl⟩ := he
  exact ⟨lt, lo, hi⟩

open Elixir.Decimal.NormalizeLawsTest in
theorem normalize_rounded (x : Term)
    (requires : «normalize_rounded:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_rounded:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«normalize_rounded:requires/1», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨hf, hn⟩ := requires
  obtain ⟨s, c, e, -, rfl⟩ := finite_spec hf
  obtain ⟨lt, lo, hi⟩ := normal_rnd hn
  refine ⟨0, fun depth _ => ?_⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «normalize_rounded:ensures/1», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind (normalize_rnd _ s c e lt lo hi)
  simp only [rounded_spec, Result.ofExcept_ok, rok_bind, stripped_tuple, decimal_tuple, rnd_sign,
    Erlang.erlang.«==/2_self», Term.true]
  exact writes_ok _

open Elixir.Decimal.NormalizeLawsTest in
theorem normalize_idempotent_rounded (x : Term)
    (requires : «normalize_idempotent_rounded:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_idempotent_rounded:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«normalize_idempotent_rounded:requires/1», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨hf, hn⟩ := requires
  obtain ⟨s, c, e, -, rfl⟩ := finite_spec hf
  obtain ⟨lt, lo, hi⟩ := normal_rnd hn
  obtain ⟨lt', lo', hi', fix⟩ := strip_bounds _ _ lt lo
    (by have := ndig_le_of_lt _ 34 (by omega) lt; omega)
  refine ⟨0, fun depth _ => ?_⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «normalize_idempotent_rounded:ensures/1», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind (normalize_rnd _ s c e lt lo hi)
  apply writes_bind (normalize_writes _ s _ _ lt' lo' hi')
  apply writes_bind (normalize_rnd _ s c e lt lo hi)
  rw [fix]
  simp only [Result.ofExcept_ok, Erlang.erlang.«==/2_self», Term.true]
  exact writes_ok _

end DecimalLaws
