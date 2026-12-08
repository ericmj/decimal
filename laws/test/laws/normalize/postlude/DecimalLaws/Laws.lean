module

public import Lynx
public import DecimalLaws.Digits
public import DecimalLaws.Code
public import DecimalLaws.Context
public import DecimalLaws.Run
public import Elixir.Decimal.NormalizeLawsTest
public import Elixir.DecimalLaws
public import Erlang.program

@[expose] public section

open Lynx

namespace DecimalLaws

open Elixir.Decimal.NormalizeLawsTest Elixir.DecimalLaws

theorem representable_spec {x : Term} (h : «representable?/1» x = .ok Term.true) :
    ∃ (s : Int) (c : Nat) (e : Int), x = .tuple ⟨[.integer s, .integer c, .integer e]⟩ ∧
      (s = 1 ∨ s = -1) ∧ c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 := by
  unfold «representable?/1» at h
  split at h
  · rename_i sign coef exp
    simp only [«finite?/1», Term.true, Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hs, hc⟩, hc0⟩, he⟩, hc34⟩, he0⟩, he1⟩ := h
    cases coef <;> simp at hc
    cases exp <;> simp at he
    rename_i c e
    simp [Term.isMember_cons] at hs
    simp at hc0 hc34 he0 he1
    have hs' : sign = .integer 1 ∨ sign = .integer (-1) := by
      by_cases h1 : sign = .integer 1 <;> simp_all
    rcases hs' with rfl | rfl
    · exact ⟨1, c.toNat, e, by simp; omega, by simp, by omega, by omega, by omega⟩
    · exact ⟨-1, c.toNat, e, by simp; omega, by simp, by omega, by omega, by omega⟩
  · simp at h

theorem run_normalize {β : Type} (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e + ndigits c - 1 ≤ 6144)
    (env : Environment) (g : Good env) (k : Term → Result β) (v : Outcome β)
    (hk : ∀ env', Good env' → ((k (dec s (strip c e).1 (strip c e).2)).run env' []).1 = v) :
    (((Elixir.Decimal.«normalize/1» disp (dec s c e)).bind k).run env []).1 = v := by
  obtain ⟨env', g', h⟩ := normalize_run disp s c e lt lo hi env g k []
  rw [h]
  exact hk env' g'

theorem strip_bounds (c : Nat) (e : Int) (lt : c < 10 ^ 34) (lo : -6176 ≤ e)
    (hi : e + ndigits c - 1 ≤ 6144) :
    (strip c e).1 < 10 ^ 34 ∧ -6176 ≤ (strip c e).2 ∧
      (strip c e).2 + ndigits (strip c e).1 - 1 ≤ 6144 ∧
      strip (strip c e).1 (strip c e).2 = strip c e := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · have : strip 0 e = (0, 0) := by simp [strip]
    rw [this]
    have : ndigits 0 = 1 := by simp [ndigits]
    simp [this, strip]
  · obtain ⟨k, hc, he, hr, hp⟩ := strip_spec c e pos
    have hk := ndigits_mul (strip c e).1 k hp
    rw [← hc] at hk
    have le : (strip c e).1 ≤ c := by
      have h1 : 1 ≤ 10 ^ k := Nat.pow_pos (by omega)
      calc (strip c e).1 = (strip c e).1 * 1 := (Nat.mul_one _).symm
        _ ≤ (strip c e).1 * 10 ^ k := Nat.mul_le_mul_left _ h1
        _ = c := hc.symm
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [strip_self _ _ hr]

theorem integer_compare_self (n : Int) : «integer_compare/2» (.integer n) (.integer n) = .ok (.atom "eq") := by
  unfold «integer_compare/2»
  simp [Erlang.erlang.«</2_integers», Erlang.erlang.«>/2_integers»]

theorem min_ints (a b : Int) :
    Erlang.erlang.«min/2» (.integer a) (.integer b) = .ok (.integer (min a b)) := by
  simp [Erlang.erlang.«min/2», Int.isLE_compare, Int.min_def]
  split <;> rfl

theorem value_compare_eq (s : Int) (c1 : Nat) (e1 : Int) (c2 : Nat) (e2 : Int) (a b : Nat)
    (ha : e1 - min e1 e2 = a) (hb : e2 - min e1 e2 = b) (heq : (c1 : Int) * 10 ^ a = c2 * 10 ^ b) :
    «value_compare/2» (dec s c1 e1) (dec s c2 e2) = .ok (.atom "eq") := by
  unfold «value_compare/2»
  dl_maps
  simp only [min_ints, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», ha, hb, test_pow10]
  have : s * (c1 : Int) * 10 ^ a = s * c2 * 10 ^ b := by rw [Int.mul_assoc, heq, ← Int.mul_assoc]
  rw [this, integer_compare_self]

theorem value_compare_norm (s : Int) (c : Nat) (e : Int) :
    «value_compare/2» (dec s (strip c e).1 (strip c e).2) (dec s c e) = .ok (.atom "eq") := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · rw [show strip 0 e = (0, 0) by simp [strip]]
    exact value_compare_eq s 0 0 0 e (0 - min 0 e).toNat (e - min 0 e).toNat (by omega) (by omega)
      (by simp)
  · obtain ⟨k, hc, he, -, -⟩ := strip_spec c e pos
    apply value_compare_eq s _ _ c e k 0 (by rw [he]; omega) (by rw [he]; omega)
    conv => rhs; rw [hc]
    simp [Int.natCast_mul, Int.natCast_pow]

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

theorem eq_self_term (t : Term) : Erlang.erlang.«==/2» t t = .ok (.atom "true") := by
  simp [Erlang.erlang.«==/2»]

theorem decimal_tuple (s : Int) (c : Nat) (e : Int) :
    «decimal/1» (.tuple ⟨[.integer s, .integer c, .integer e]⟩) = .ok (dec s c e) := rfl

theorem element_tuple (s : Int) (c : Nat) (e : Int) :
    Erlang.erlang.«element/2» (.integer 1) (.tuple ⟨[.integer s, .integer c, .integer e]⟩) =
      .ok (.integer s) := rfl

theorem normalize_value (x : Term)
    (requires : «normalize_value:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_value:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, rfl, -, lt, lo, hi⟩ := representable_spec requires
  have hd := ndigits_le_of_lt c 34 (by omega) lt
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «normalize_value:ensures/1», decimal_tuple, bind, rofExcept_ok, rok_bind]
  unfold Lynx.sequential
  apply run_normalize _ s c e lt lo (by omega) {} (Or.inl rfl)
  intro env' _
  simp only [rofExcept_ok, rok_bind, value_compare_norm, eq_atoms, ite_true, Term.true,
    Result.ok_apply]

theorem normalize_canonical (x : Term)
    (requires : «normalize_canonical:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_canonical:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, rfl, -, lt, lo, hi⟩ := representable_spec requires
  have hd := ndigits_le_of_lt c 34 (by omega) lt
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «normalize_canonical:ensures/1», decimal_tuple, bind, rofExcept_ok, rok_bind]
  unfold Lynx.sequential
  apply run_normalize _ s c e lt lo (by omega) {} (Or.inl rfl)
  intro env' _
  simp only [rofExcept_ok, rok_bind, element_tuple, canonical_norm, Term.true, Result.ok_apply]

theorem normalize_idempotent (x : Term)
    (requires : «normalize_idempotent:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «normalize_idempotent:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, rfl, -, lt, lo, hi⟩ := representable_spec requires
  have hd := ndigits_le_of_lt c 34 (by omega) lt
  obtain ⟨lt', lo', hi', fix⟩ := strip_bounds c e lt lo (by omega)
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «normalize_idempotent:ensures/1», decimal_tuple, bind, rofExcept_ok, rok_bind]
  unfold Lynx.sequential
  apply run_normalize _ s c e lt lo (by omega) {} (Or.inl rfl)
  intro env1 g1
  apply run_normalize _ s _ _ lt' lo' hi' env1 g1
  intro env2 g2
  apply run_normalize _ s c e lt lo (by omega) env2 g2
  intro env3 _
  rw [fix]
  simp only [rofExcept_ok, eq_self_term, Term.true, Result.ok_apply]

theorem run_context1 {β : Type} (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e + ndigits c - 1 ≤ 6144)
    (env : Environment) (g : Good env) (k : Term → Result β) (v : Outcome β)
    (hk : ∀ env', Good env' → ((k (dec s c e)).run env' []).1 = v) :
    (((Elixir.Decimal.«context/1» disp (dec s c e)).bind k).run env []).1 = v := by
  obtain ⟨env', g', h⟩ := context1_run_any disp s c e lt lo hi env g k []
  rw [h]
  exact hk env' g'

theorem update_sign (v s : Int) (c : Nat) (e : Int) :
    Erlang.maps.«update/3» (.atom "sign") (.integer v) (dec s c e) = .ok (dec v c e) := rfl

theorem is_map_dec (s : Int) (c : Nat) (e : Int) :
    Erlang.erlang.«is_map/1» (dec s c e) = .ok (.atom "true") := rfl

/-- `negate/1` takes one level of the call depth, as Lean can't show its
recursion through `decimal/1` terminates, and runs `context/1` on the struct
with its sign flipped. -/
theorem negate_dec (disp d : Dispatcher) (h : disp.inner = some d) (s : Int) (c : Nat) (e : Int) :
    Elixir.Decimal.«negate/1» disp (dec s c e) = Elixir.Decimal.«context/1» d (dec (-s) c e) := by
  cases disp
  subst h
  unfold Elixir.Decimal.«negate/1»
  dl_maps
  simp only [Erlang.erlang.«-/1_integer», rofExcept_ok, rok_bind, is_map_dec, rguard_true, update_sign]

theorem abs_dec (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    Elixir.Decimal.«abs/1» disp (dec s c e) = Elixir.Decimal.«context/1» disp (dec 1 c e) := by
  unfold Elixir.Decimal.«abs/1»
  dl_maps
  simp only [rofExcept_ok, rok_bind, is_map_dec, rguard_true, update_sign]

theorem negated_tuple (s : Int) (c : Nat) (e : Int) :
    «negated/1» (.tuple ⟨[.integer s, .integer c, .integer e]⟩) =
      .ok (.tuple ⟨[.integer (-s), .integer c, .integer e]⟩) := rfl

theorem absolute_tuple (s : Int) (c : Nat) (e : Int) :
    «absolute/1» (.tuple ⟨[.integer s, .integer c, .integer e]⟩) =
      .ok (.tuple ⟨[.integer 1, .integer c, .integer e]⟩) := rfl

theorem decimal_tuple_one (c : Nat) (e : Int) :
    «decimal/1» (.tuple ⟨[.integer 1, .integer c, .integer e]⟩) = .ok (dec 1 c e) := rfl

theorem negate_representable (x : Term)
    (requires : «negate_representable:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «negate_representable:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, rfl, -, lt, lo, hi⟩ := representable_spec requires
  have hd := ndigits_le_of_lt c 34 (by omega) lt
  refine ⟨1, fun depth hdep => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «negate_representable:ensures/1», decimal_tuple, bind, rofExcept_ok, rok_bind]
  rw [negate_dec (Dispatcher.ofTable Erlang.program.fun_table (d + 1))
    (Dispatcher.ofTable Erlang.program.fun_table d) rfl]
  unfold Lynx.sequential
  apply run_context1 _ (-s) c e lt lo (by omega) {} (Or.inl rfl)
  intro env' _
  simp only [rofExcept_ok, rok_bind, negated_tuple, decimal_tuple, eq_self_term, Term.true,
    Result.ok_apply]

theorem abs_representable (x : Term)
    (requires : «abs_representable:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «abs_representable:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, rfl, -, lt, lo, hi⟩ := representable_spec requires
  have hd := ndigits_le_of_lt c 34 (by omega) lt
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «abs_representable:ensures/1», decimal_tuple, bind, rofExcept_ok, rok_bind]
  rw [abs_dec]
  unfold Lynx.sequential
  apply run_context1 _ 1 c e lt lo (by omega) {} (Or.inl rfl)
  intro env' _
  simp only [rofExcept_ok, rok_bind, absolute_tuple, decimal_tuple_one, eq_self_term, Term.true,
    Result.ok_apply]

end DecimalLaws
