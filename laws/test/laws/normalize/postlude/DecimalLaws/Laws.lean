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

@[expose] public section

open Lynx

/-!
The laws of `normalize/1`, `negate/1` and `abs/1` on representable decimals.
`normalize/1` strips the trailing zeros of the coefficient and runs
`context/1` on the result, which a stripped representable value passes
unchanged (`normalize_writes`), as `negate/1` and `abs/1` pass theirs.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem normalize_writes (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e + ndig c - 1 ≤ 6144) :
    Writes («normalize/1» disp (dec s c e)) (dec s (strip c e).1 (strip c e).2) := by
  unfold «normalize/1»
  dl_maps
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · have h0 : ((0 : Nat) : Int) = 0 := rfl
    simp only [Erlang.erlang.«==/2_integers», h0, ite_true, Term.true, Result.ofExcept_ok, rok_bind]
    rw [show strip 0 e = (0, 0) by simp [strip]]
    exact writes_ok _
  have nz : ¬ ((c : Int) = 0) := by omega
  simp only [Erlang.erlang.«==/2_integers», nz, ite_false, Term.false, Result.ofExcept_ok, rok_bind,
    Erlang.erlang.«rem/2_nonneg» (c : Int) 10 (by omega) (by decide), Erlang.erlang.«/=/2_integers»]
  have hd := ndig_le_of_lt c 34 (by omega) lt
  by_cases r : c % 10 = 0
  · have r' : (c : Int) % 10 = 0 := by omega
    simp only [r', ite_true, Result.ofExcept_ok, rok_bind, strip_code]
    obtain ⟨k', hc, he, hr, hp⟩ := strip_spec c e pos
    have hk := ndig_mul (strip c e).1 k' hp
    rw [← hc] at hk
    exact context1_exact disp s _ _ (by omega) (by omega) (by omega)
  · have r' : ¬ (c : Int) % 10 = 0 := by omega
    simp only [r', ite_false, Term.true]
    rw [strip_self c e r]
    exact context1_exact disp s c e hd lo hi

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
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [strip_self _ _ hr]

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

end DecimalLaws
