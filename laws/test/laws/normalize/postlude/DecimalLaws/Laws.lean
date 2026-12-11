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
public import DecimalLaws.AnyCtx

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The laws of `normalize/1`, `negate/1`, `abs/1` and `apply_context/1`.
`normalize/1` runs `context/1` on a finite decimal and strips the trailing
zeros of what that returns (`normalize_dec`, `normalize_code`). A
representable value passes `context/1` unchanged (`normalize_writes`), as
`negate/1`, `abs/1` and `apply_context/1` pass theirs, except that `negate/1`
gives a zero sign 1 under the default context (`negate_zero`). A longer
coefficient rounds to `rounded/1` of the input (`normalize_rnd`). Two nonzero
decimals have the same normal form exactly when they have the same value
(`strip_eq_iff`). Stripping the zeros doesn't touch the process dictionary, so
`normalize/1` leaves the flags `context/1` leaves (`normalize_leaves`), and a
zero outside etiny to emax is clamped with Clamped signalled
(`ctx4_clamp_leaves`).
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

/-- `normalize/1` of a finite decimal runs `context/1` on it and strips the
trailing zeros of the result. -/
theorem normalize_dec (disp : Dispatcher) (s c e : Int) :
    «normalize/1» disp (dec s c e) =
      («context/1» disp (dec s c e) >>= fun t => Result.ofExcept («strip_rounded/1» t)) := by
  unfold «normalize/1»
  dl_maps

theorem normalize_code (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) (s' : Int) (q : Nat) (e' : Int)
    (h : Writes («context/1» disp (dec s c e)) (dec s' q e')) :
    Writes («normalize/1» disp (dec s c e)) (dec s' (strip q e').1 (strip q e').2) := by
  rw [normalize_dec]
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
    Writes («normalize/1» disp (dec s c e)) (dec s (strip c e).1 (strip c e).2) :=
  normalize_code disp s c e s c e (context1_exact disp s c e (ndig_le_of_lt c 34 (by omega) lt) lo hi)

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
recursion through `decimal/1` terminates, and runs `context/1` on a nonzero
struct with its sign flipped. -/
theorem negate_dec (disp d : Dispatcher) (h : disp.inner = some d) (s : Int) (c : Nat) (e : Int) (c0 : c ≠ 0) :
    Elixir.Decimal.«negate/1» disp (dec s c e) = Elixir.Decimal.«context/1» d (dec (-s) c e) := by
  cases disp
  subst h
  unfold Elixir.Decimal.«negate/1»
  dl_maps
  split
  · rename_i heq; simp at heq; omega
  · simp only [Erlang.erlang.«-/1_integer», Result.ofExcept_ok, rok_bind, is_map_dec, Term.true, rguard_true,
      update_sign]

/-- `negate/1` of a zero under the default context, which rounds half up, runs
`context/1` on the zero with sign 1. -/
theorem negate_zero (disp d : Dispatcher) (h : disp.inner = some d) (s e : Int) (v : Term)
    (hv : Writes (Elixir.Decimal.«context/1» d (dec 1 0 e)) v) :
    Writes (Elixir.Decimal.«negate/1» disp (dec s 0 e)) v := by
  cases disp
  subst h
  unfold Elixir.Decimal.«negate/1»
  dl_maps
  rw [bind_assoc]
  apply writes_ctx_get
  intro G
  simp only [ctx_keys_rounding, Result.pure_eq_ok, rok_bind, eq_atoms, String.reduceEq, decide_false, boolT_false,
    Result.ofExcept_ok, update_sign]
  exact hv

theorem abs_dec (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    Elixir.Decimal.«abs/1» disp (dec s c e) = Elixir.Decimal.«context/1» disp (dec 1 c e) := by
  unfold Elixir.Decimal.«abs/1»
  dl_maps
  simp only [Result.ofExcept_ok, rok_bind, is_map_dec, Term.true, rguard_true, update_sign]

open Elixir.Decimal.NormalizeLawsTest in
theorem negated_zero (s e : Int) :
    «negated/1» (.tuple #[.integer s, .integer 0, .integer e]) =
      .ok (.tuple #[.integer 1, .integer 0, .integer e]) := rfl

open Elixir.Decimal.NormalizeLawsTest in
theorem negated_tuple (s : Int) (c : Nat) (e : Int) (c0 : c ≠ 0) :
    «negated/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer (-s), .integer c, .integer e]) := by
  have c0' : (c : Int) ≠ 0 := by omega
  unfold «negated/1»
  split
  · rename_i heq; simp at heq; omega
  · rename_i heq
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp [Erlang.erlang.«-/1_integer»]
  all_goals simp_all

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
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · apply writes_bind (negate_zero (Dispatcher.ofTable Erlang.program.fun_table (d + 1))
      (Dispatcher.ofTable Erlang.program.fun_table d) rfl s e _ (context1_rep _ 1 0 e (by decide) lo hi))
    simp only [Int.natCast_zero, Result.ofExcept_ok, rok_bind, negated_zero, decimal_tuple,
      Erlang.erlang.«==/2_self», Term.true]
    exact writes_ok _
  · rw [negate_dec (Dispatcher.ofTable Erlang.program.fun_table (d + 1))
      (Dispatcher.ofTable Erlang.program.fun_table d) rfl s c e (by omega)]
    apply writes_bind (context1_rep _ (-s) c e lt lo hi)
    simp only [Result.ofExcept_ok, rok_bind, negated_tuple s c e (by omega), decimal_tuple, Erlang.erlang.«==/2_self»,
      Term.true]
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
    rw [r0] at lo hi ⊢
    exact normalize_code disp s 0 e s 0 e (context1_rep disp s 0 e (by decide) lo hi)
  · have hw := context1_writes4 disp _ _ (fun G =>
      ctx4_rounded disp s c e false (by omega) (fun h => by cases h) lo hi G)
    have := normalize_code disp s c e _ _ _ hw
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

/-- From every environment whose context is the default one without flags, `r`
returns `v` and leaves the default context with flags `F`. -/
def Leaves (r : Result Term) (v F : Term) : Prop :=
  ∀ env, ctxVal env = ctxF .nil → ∃ env', Reach env r v env' ∧ ctxVal env' = ctxF F

theorem ctxVal_put (env : Environment) (F : Term) :
    ctxVal { env with pdict := Term.mapPut ctxKey (ctxF F) env.pdict } = ctxF F := by
  simp only [ctxVal, lookupCtx]
  rw [lookup_mapPut]
  rfl

theorem set_default_reach (D : Dispatcher) (C : Term) (G : List String) (hC : C = ctxF (atoms G))
    (env : Environment) :
    Reach env (Elixir.Decimal.Context.«set/1» D C) (.atom "ok")
      { env with pdict := Term.mapPut ctxKey C env.pdict } := by
  subst hC
  obtain ⟨w, hw⟩ := put_reach D ctxKey (ctxF (atoms G)) env
  simp only [Elixir.Decimal.Context.«set/1», ctx_keys_struct, validate_ctx, Result.ofExcept_ok, rok_bind]
  exact Reach.bind hw (Reach.ok _ _)

theorem recF_ne_nil (L G : List String) (h : G ≠ []) : recF L G ≠ [] := by
  induction L generalizing G with
  | nil => exact h
  | cons a L ih =>
    apply ih
    split
    · exact h
    · simp

theorem ne_exact_cons_nil (a b : Term) : Erlang.erlang.«=/=/2» (.cons a b) .nil = .ok Term.true := by
  simp only [Erlang.erlang.«=/=/2», Term.equalExact_eq_decide, Term.fuel]
  simp [Term.compareExact, Term.Compare.compareStep]

/-- `handle_error/4` under the default context without flags records the
signals `L` in its flags. -/
theorem handle_error_leaves (D : Dispatcher) (L : List String) (hL : okSigs L) (R : Term) :
    Leaves («handle_error/4» D (atoms L) (.atom "nil") R (ctxF .nil)) (.tuple #[.atom "ok", R])
      (atoms (recF L [])) := by
  intro env henv
  cases L with
  | nil => exact ⟨env, Reach.ok _ _, henv⟩
  | cons a L =>
    have rs := record_signals_ok (a :: L) [] hL
    have ne : Erlang.erlang.«=/=/2» (atoms (recF (a :: L) [])) .nil = .ok Term.true := by
      obtain ⟨b, B, hb⟩ : ∃ b B, recF (a :: L) [] = b :: B := by
        cases h : recF (a :: L) [] with
        | nil => exact absurd h (recF_ne_nil L _ (by simp))
        | cons b B => exact ⟨b, B, rfl⟩
      rw [hb, atoms_cons]
      exact ne_exact_cons_nil _ _
    rw [atoms_nil] at rs
    rw [atoms_cons] at rs ⊢
    simp only [«handle_error/4», «do_handle_error/4», Erlang.erlang.«is_list/1», Result.guard_eq,
      Result.tryWith_ok, isMember_ctx, Result.ofExcept_ok, ctx_keys_flags, rs, Term.true, Term.false,
      Term.atom.injEq, String.reduceEq, reduceCtorEq, imp_self, pure_bind, rok_bind]
    simp only [ne, Result.ofExcept_ok, rok_bind, is_map_ctx, Result.tryWith_ok, Term.true, update_ctx,
      bind_assoc]
    exact ⟨_, Reach.bind (set_default_reach D _ _ rfl env) (Reach.ok _ _), ctxVal_put env _⟩

theorem context1_leaves (D : Dispatcher) (num v F : Term)
    (h : Leaves («context/4» D num .nil (.atom "false") (ctxF .nil)) v F) :
    Leaves («context/1» D num) v F := by
  intro env henv
  obtain ⟨env', h1, h2⟩ := h env henv
  refine ⟨env', ?_, h2⟩
  simp only [«context/1», «context/2», «context/3»]
  rw [ctx_get_bind]
  refine Reach.get ?_
  rw [henv]
  exact h1

/-- `context/4` returns a zero whose exponent is from etiny to emax as is,
without signals. -/
theorem ctx4_zero_leaves (D : Dispatcher) (s e : Int) (h1 : -6176 ≤ e) (h2 : e ≤ 6144) :
    Leaves («context/4» D (dec s 0 e) .nil (.atom "false") (ctxF .nil)) (dec s 0 e) .nil := by
  intro env henv
  refine ⟨env, ?_, henv⟩
  simp only [«context/4», ctx_keys_struct, «context/5», Int.natCast_zero, dec_keys_coef, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const,
    exponent_limits_zero s e _ _ _ _ h1 h2, ofExcept_ok_bind]
  have hm : «merge_signals/3» Term.nil Term.nil Term.nil = .ok Term.nil := by simp [«merge_signals/3»]
  simp only [hm, ofExcept_ok_bind, «handle_error/4»]
  exact Reach.ok _ _

theorem exponent_limits_clamp (s e : Int) (dg F u b : Term) (h : e < -6176 ∨ 6144 < e) :
    «exponent_limits/5» (dec s 0 e) dg (ctxF F) u b =
      .ok (.tuple #[dec s 0 (if 6144 < e then 6144 else -6176), atoms ["clamped"]]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  rcases h with h | h
  · have n1 : ¬ (6144 : Int) < e := by omega
    simp [ctx_keys_emax_emin, ne_int_atom, Term.true, cmp_gt, cmp_lt, etiny_ctx, is_map_dec, update_exp_dec, n1, h,
      boolT, atoms]
  · simp [ctx_keys_emax_emin, ne_int_atom, Term.true, cmp_gt, cmp_lt, etiny_ctx, is_map_dec, update_exp_dec, h,
      boolT, atoms]

theorem merge_clamped : «merge_signals/3» Term.nil Term.nil (atoms ["clamped"]) = .ok (atoms ["clamped"]) := by
  rw [atoms_cons, «merge_signals/3»]
  · simp only [reduceCtorEq, imp_self, forall_const, Lynx.Except.ok_bind]
    rw [show (Term.nil : Term) = atoms [] from rfl, put_uniq_atoms, Lynx.Except.ok_bind, ← atoms_cons,
      put_uniq_atoms]
    rfl
  all_goals (intro _ h; cases h)

/-- `context/4` clamps a zero whose exponent is outside etiny to emax to the
nearer bound and signals Clamped. -/
theorem ctx4_clamp_leaves (D : Dispatcher) (s e : Int) (h : e < -6176 ∨ 6144 < e) :
    Leaves («context/4» D (dec s 0 e) .nil (.atom "false") (ctxF .nil))
      (dec s 0 (if 6144 < e then 6144 else -6176)) (atoms ["clamped"]) := by
  intro env henv
  obtain ⟨env', hr, hv⟩ := handle_error_leaves D ["clamped"] (by simp [okSigs, okSig])
    (dec s 0 (if 6144 < e then 6144 else -6176)) env henv
  refine ⟨env', ?_, hv⟩
  simp only [«context/4», ctx_keys_struct, «context/5», Int.natCast_zero, dec_keys_coef, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const,
    exponent_limits_clamp s e _ _ _ _ h, ofExcept_ok_bind, merge_clamped]
  exact Reach.bind hr (Reach.ok _ _)

/-- `strip_rounded/1` returns a value. -/
def StripOk (R : Term) : Prop := ∃ w, «strip_rounded/1» R = .ok w

theorem stripOk_dec (s : Int) (c : Nat) (e : Int) : StripOk (dec s c e) := ⟨_, strip_rounded_dec s c e⟩

/-- The default context rounds an overflow half up, to infinity. -/
theorem overflow_result_inf (s c e : Int) (F : Term) :
    ∃ R, «overflow_result/2» (dec s c e) (ctxF F) = .ok R ∧ StripOk R := by
  refine ⟨.map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "exp", .integer 0), (.atom "sign", .integer s),
    (.atom "coef", .atom "inf")], ?_, _, rfl⟩
  simp [«overflow_result/2», dec_keys_sign, ctx_keys_struct_rounding, «overflow_to_infinity?/2»,
    Lynx.Except.guard_ok, Term.isMember, atom_equalExact]

/-- `subnormal_ok` with a result that `strip_rounded/1` takes. -/
theorem subnormal_strip (s : Int) (c : Nat) (e : Int) (b : Bool) (F : Term) :
    ∃ R : Term, ∃ L : List String, okSigs L ∧
      «subnormal/3» (dec s c e) (boolT b) (ctxF F) = .ok (.tuple #[R, atoms L]) ∧ StripOk R := by
  rw [«subnormal/3»]
  simp only [dec_keys4, etiny_ctx, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», max_int, cmp_eq,
    not_bool, andAlso_bool]
  obtain ⟨dn, hdn⟩ : ∃ dn : Nat, max (-6176 - e) 0 = dn := ⟨(max (-6176 - e) 0).toNat, by omega⟩
  rw [hdn]
  by_cases direct : (decide ((dn : Int) = 0) && !b) = true
  · rw [direct]
    exact ⟨dec s c e, ["subnormal"], by simp [okSigs, okSig], by simp [boolT], stripOk_dec s c e⟩
  · have df : (decide ((dn : Int) = 0) && !b) = false := by simpa using direct
    rw [df]
    obtain ⟨q, g, r, dd⟩ := drop_digits_ok c dn (by omega) b
    simp only [boolT_false, dd, ctx_keys_rounding, increment_half_up, Lynx.Except.pure_eq_ok,
      Lynx.Except.ok_bind, guard_member_bool]
    obtain ⟨q1, hq1⟩ : ∃ q1 : Nat, (if decide (5 ≤ (g:Int)) = true then (q + 1 : Int) else q) = q1 :=
      ⟨if 5 ≤ g then q + 1 else q, by by_cases h : 5 ≤ g <;> simp [h] <;> omega⟩
    have sig : (if decide (5 ≤ (g:Int)) = true then Erlang.erlang.«+/2» (Term.integer ↑q) (Term.integer 1)
        else Except.ok (Term.integer ↑q)) = Except.ok (Term.integer q1) := by
      rw [← hq1]; split <;> simp
    rw [sig]
    simp only [Lynx.Except.ok_bind, cmp_eq, cmp_ne, orElse_bool, guard_bool_ne, cmp_gt,
      Erlang.erlang.«+/2_integers»]
    generalize decide ((q1 : Int) = 0) = z
    generalize (!decide ((g : Int) = 0) || r) = lost
    generalize decide ((0 : Int) < dn) = pos
    have hR := stripOk_dec s q1 (e + dn)
    cases z <;> cases lost <;> cases pos
    · exact ⟨_, ["subnormal"], by simp [okSigs, okSig], by simp [dec, atoms, boolT], hR⟩
    · exact ⟨_, ["subnormal", "rounded"], by simp [okSigs, okSig], by simp [dec, atoms, boolT], hR⟩
    · exact ⟨_, ["underflow", "subnormal", "inexact", "rounded"], by simp [okSigs, okSig],
        by simp [dec, atoms, boolT], hR⟩
    · exact ⟨_, ["underflow", "subnormal", "inexact", "rounded"], by simp [okSigs, okSig],
        by simp [dec, atoms, boolT], hR⟩
    all_goals exact ⟨_, ["underflow", "subnormal", "inexact", "rounded", "clamped"], by simp [okSigs, okSig],
      by simp [dec, atoms, boolT], hR⟩

/-- `exponent_limits_ok` with a result that `strip_rounded/1` takes. -/
theorem exponent_limits_strip (s : Int) (q : Nat) (e : Int) (dg : Nat) (F : Term) (s0 : Int) (c0 : Nat)
    (e0 : Int) (b : Bool) :
    ∃ R : Term, ∃ L : List String, okSigs L ∧
      «exponent_limits/5» (dec s q e) (.integer dg) (ctxF F) (dec s0 c0 e0) (boolT b) =
        .ok (.tuple #[R, atoms L]) ∧ StripOk R := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  by_cases q0 : q = 0
  · subst q0
    simp only [Int.natCast_zero, ctx_keys_emax_emin, ne_int_atom, Term.true, Lynx.Except.andAlso_true,
      cmp_gt, cmp_lt, etiny_ctx, Lynx.Except.ok_bind, is_map_dec, Lynx.Except.guard_ok, update_exp_dec,
      Lynx.Except.pure_eq_ok]
    generalize decide ((6144 : Int) < e) = hi
    generalize decide (e < (-6176 : Int)) = lo
    cases hi <;> cases lo
    · exact ⟨dec s 0 e, [], by simp [okSigs], by simp [boolT, atoms], stripOk_dec s 0 e⟩
    · exact ⟨dec s 0 (-6176), ["clamped"], by simp [okSigs, okSig], by simp [boolT, atoms],
        stripOk_dec s 0 (-6176)⟩
    all_goals exact ⟨dec s 0 6144, ["clamped"], by simp [okSigs, okSig], by simp [boolT, atoms],
      stripOk_dec s 0 6144⟩
  · have q0' : (q : Int) ≠ 0 := by omega
    simp only [dec_keys_struct_exp, ctx_keys_struct,
      Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ctx_keys_emax,
      ctx_keys_emin, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq,
      coef_length_nat, cmp_lt]
    by_cases hi : (6144 : Int) < e + dg - 1
    · obtain ⟨R, hR, hS⟩ := overflow_result_inf s q e F
      refine ⟨R, ["overflow", "inexact", "rounded"], by simp [okSigs, okSig], ?_, hS⟩
      split
      · rename_i heq; simp at heq; omega
      · simp [hi, hR, atoms]
    by_cases lo : e + dg - 1 < (-6143 : Int)
    · obtain ⟨R, L, hL, hs, hS⟩ := subnormal_strip s0 c0 e0 b F
      refine ⟨R, L, hL, ?_, hS⟩
      split
      · rename_i heq; simp at heq; omega
      · simp [hi, lo, hs]
    by_cases tiny : e + dg - 1 = (-6143 : Int) ∧ e0 + ndig c0 - 1 < (-6143 : Int)
    · obtain ⟨R, L, hL, hs, hS⟩ := subnormal_strip s0 c0 e0 b F
      refine ⟨R, L, hL, ?_, hS⟩
      split
      · rename_i heq; simp at heq; omega
      · simp [hi, lo, hs, tiny.1, tiny.2, andAlso_bool]
    · refine ⟨dec s q e, [], by simp [okSigs], ?_, stripOk_dec s q e⟩
      split
      · rename_i heq; simp at heq; omega
      · by_cases t1 : e + dg - 1 = (-6143 : Int)
        · have t2 : ¬ e0 + ndig c0 - 1 < (-6143 : Int) := fun h => tiny ⟨t1, h⟩
          simp [hi, lo, t1, t2, boolT, atoms]
        · simp [hi, lo, t1, boolT, atoms]

/-- `context/4` without a sticky bit under the default context without flags
returns a value that `strip_rounded/1` takes. -/
theorem ctx4_leaves (D : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    ∃ R F, StripOk R ∧ Leaves («context/4» D (dec s c e) .nil (.atom "false") (ctxF .nil)) R F := by
  by_cases c0 : c = 0
  · subst c0
    by_cases range : -6176 ≤ e ∧ e ≤ 6144
    · exact ⟨_, _, stripOk_dec s 0 e, ctx4_zero_leaves D s e range.1 range.2⟩
    · exact ⟨_, _, stripOk_dec s 0 _, ctx4_clamp_leaves D s e (by omega)⟩
  have c0' : (c : Int) ≠ 0 := by omega
  by_cases fits : (ndig c : Int) ≤ 34 ∧ ¬ (6144 < e + ndig c - 1) ∧ ¬ (e + ndig c - 1 < -6143)
  · refine ⟨_, .nil, stripOk_dec s c e, fun env henv => ⟨env, ?_, henv⟩⟩
    simp only [«context/4», ctx_keys_struct, «context/5», dec_keys_coef, Term.atom.injEq, String.reduceEq,
      imp_self, reduceCtorEq, false_and, and_false, forall_const]
    split
    · rename_i heq; simp at heq; omega
    · simp only [dec_keys3, Result.guard_eq, Result.tryWith_ok, Term.isMember, atom_equalExact, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, coef_length_nat, Result.ofExcept_ok,
        rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», ctx_keys_precision, ctx_keys_emax,
        ctx_keys_emin, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int, not_bool, rand_bool]
      have cond : (decide ((ndig c : Int) ≤ 34) && !decide (6144 < e + ndig c - 1) &&
          !decide (e + ndig c - 1 < -6143)) = true := by simp [fits]
      rw [cond]
      exact Reach.ok _ _
  · obtain ⟨q, e', PS, dg, hq, hPS, hp, -⟩ :=
      precision_ok s c e (.integer (ndig c)) (ndig c) (Or.inr ⟨rfl, rfl⟩) false
    obtain ⟨qn, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain ⟨R, ES, hES, hx, hR⟩ := exponent_limits_strip s qn e' dg .nil s c e false
    obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES hPS hES
    refine ⟨R, atoms (recF S []), hR, fun env henv => ?_⟩
    obtain ⟨env', hr, hv⟩ := handle_error_leaves D S hS R env henv
    refine ⟨env', ?_, hv⟩
    simp only [«context/4», ctx_keys_struct, «context/5», dec_keys_coef, Term.atom.injEq, String.reduceEq,
      imp_self, reduceCtorEq, false_and, and_false, forall_const]
    split
    · rename_i heq; simp at heq; omega
    · simp only [dec_keys3, Result.guard_eq, Result.tryWith_ok, Term.isMember, atom_equalExact, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, coef_length_nat, Result.ofExcept_ok,
        rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», ctx_keys_precision, ctx_keys_emax,
        ctx_keys_emin, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int, not_bool, ctx_keys_rounding,
        rand_bool]
      have cond : (decide ((ndig c : Int) ≤ 34) && !decide (6144 < e + ndig c - 1) &&
          !decide (e + ndig c - 1 < -6143)) = false := by
        by_cases h1 : (ndig c : Int) ≤ 34 <;> by_cases h2 : (6144 : Int) < e + ndig c - 1 <;>
          by_cases h3 : e + ndig c - 1 < (-6143 : Int) <;> simp [h1, h2, h3] <;> omega
      rw [cond]
      simp only [boolT_false] at hp hx
      simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
      exact Reach.bind hr (Reach.ok _ _)

/-- `normalize/1` leaves the flags `context/1` leaves and returns its result
with the trailing zeros stripped. -/
theorem normalize_leaves (D : Dispatcher) (s c e : Int) (R w F : Term)
    (h : Leaves («context/1» D (dec s c e)) R F) (hw : «strip_rounded/1» R = .ok w) :
    Leaves («normalize/1» D (dec s c e)) w F := by
  intro env henv
  obtain ⟨env', h1, h2⟩ := h env henv
  refine ⟨env', ?_, h2⟩
  rw [normalize_dec]
  refine Reach.bind h1 ?_
  rw [hw]
  exact Reach.ok _ _

theorem ctx_keys_flags1 (F : Term) : Term.getMapKeys [.atom "flags"] (ctxF F) = [F] := id rfl

open Elixir.Decimal.NormalizeLawsTest in
theorem normalized_reach (D : Dispatcher) (num w F : Term) (h : Leaves («normalize/1» D num) w F)
    (env : Environment) : ∃ env', Reach env («normalized/1» D num) (.tuple #[w, F]) env' := by
  obtain ⟨env2, h2, hv⟩ := h _ (ctxVal_put env .nil)
  refine ⟨env2, ?_⟩
  unfold «normalized/1»
  refine Reach.bind (set_default_reach D _ [] rfl env) (Reach.bind h2 ?_)
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [hv]
  simp only [ctx_keys_flags1, Result.pure_eq_ok, rok_bind]
  exact Reach.ok _ _

open Elixir.Decimal.NormalizeLawsTest in
theorem context_applied_reach (D : Dispatcher) (num w F : Term) (h : Leaves («apply_context/1» D num) w F)
    (env : Environment) : ∃ env', Reach env («context_applied/1» D num) (.tuple #[w, F]) env' := by
  obtain ⟨env2, h2, hv⟩ := h _ (ctxVal_put env .nil)
  refine ⟨env2, ?_⟩
  unfold «context_applied/1»
  refine Reach.bind (set_default_reach D _ [] rfl env) (Reach.bind h2 ?_)
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [hv]
  simp only [ctx_keys_flags1, Result.pure_eq_ok, rok_bind]
  exact Reach.ok _ _

theorem element2_pair (a b : Term) : Erlang.erlang.«element/2» (.integer 2) (.tuple #[a, b]) = .ok b := rfl

open Elixir.Decimal.NormalizeLawsTest in
theorem normalize_flags (x : Term)
    (requires : «normalize_flags:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_flags:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, -, rfl⟩ := finite_spec requires
  refine ⟨0, fun depth _ => ?_⟩
  obtain ⟨R, F, ⟨w, hw⟩, hR⟩ := ctx4_leaves (Dispatcher.ofTable Erlang.program.fun_table depth) s c e
  have hF := context1_leaves _ _ _ _ hR
  simp only [Lynx.apply_eq, «normalize_flags:ensures/1», decimal_tuple, ofExcept_ok_bind]
  obtain ⟨env1, h1⟩ := normalized_reach _ _ _ _ (normalize_leaves _ s c e _ _ _ hF hw) {}
  obtain ⟨env2, h2⟩ := context_applied_reach _ _ _ _ (by rw [apply_context_dec]; exact hF) env1
  refine seq_reach (env' := env2) (Reach.bind h1 ?_)
  simp only [element2_pair, Result.ofExcept_ok, rok_bind]
  refine Reach.bind h2 ?_
  simp only [element2_pair, Result.ofExcept_ok, rok_bind, Erlang.erlang.«==/2_self», Term.true]
  exact Reach.ok _ _

open Elixir.Decimal.NormalizeLawsTest in
theorem normalize_clamped_zero (s e : Term)
    (requires : «normalize_clamped_zero:requires/2» s e = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_clamped_zero:ensures/2» Erlang.program.fun_table depth s e) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«normalize_clamped_zero:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨hs, hi⟩, hr⟩ := requires
  obtain ⟨si, rfl⟩ : ∃ si : Int, s = .integer si := by
    cases s <;> simp_all [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
      Term.Compare.compareStep]
  obtain ⟨ei, rfl⟩ := is_integer_spec hi
  have h : ei < -6176 ∨ 6144 < ei := by
    by_cases h1 : ei < -6176
    · exact Or.inl h1
    · by_cases h2 : 6144 < ei
      · exact Or.inr h2
      · simp [cmp_lt, cmp_gt, h1, h2, boolT, Lynx.Except.orElse] at hr
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «normalize_clamped_zero:ensures/2», decimal_tuple, ofExcept_ok_bind]
  have hc := context1_leaves (Dispatcher.ofTable Erlang.program.fun_table depth) _ _ _
    (ctx4_clamp_leaves (Dispatcher.ofTable Erlang.program.fun_table depth) si ei h)
  have hn := normalize_leaves _ si 0 ei _ _ _ hc (strip_rounded_dec si 0 _)
  obtain ⟨env1, h1⟩ := normalized_reach _ _ _ _ hn {}
  refine seq_reach (env' := env1) (Reach.bind h1 ?_)
  have z : ∀ e', strip 0 e' = (0, 0) := fun e' => by simp [strip]
  simp only [z, Int.natCast_zero, Term.list_cons, Term.list_nil, atoms_cons, atoms_nil, Result.ofExcept_ok,
    Erlang.erlang.«==/2_self», Term.true]
  exact Reach.ok _ _

end DecimalLaws
