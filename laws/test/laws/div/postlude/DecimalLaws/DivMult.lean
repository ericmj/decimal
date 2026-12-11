module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.DivLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Common
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.Pow10
public import DecimalLaws.DivRun
public import DecimalLaws.DivMath
public import DecimalLaws.DivLaws
public import DecimalLaws.DivIntPure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Dividing an exact product by one of its factors. With a coefficient product of
at most 34 digits and an exponent within 3000 of zero, `mult/2` returns the
product as is (`mult_exact_writes`). `div/2` of `X * B` by `B` then takes the
exact branch of `div_calc/4` and drops exactly the trailing zeros it appended,
so `divQE` gives back `X` at the exponent `e1 - e2` (`divQE_mul`); a zero
product gives a zero at that exponent too (`div_zero_writes`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem div_mult_code (n : Nat) (s1 e1 s2 e2 : Int) (c1 c2 : Nat) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n)
        (dec (if s1 = s2 then 1 else -1) (c1 * c2 : Nat) (e1 + e2)) := by
  rw [ofTable_succ, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Result.pure_eq_ok, Int.natCast_mul]
  by_cases h : s1 = s2 <;> simp only [h, ↓reduceIte, Term.«true», Term.«false», rok_bind]

theorem mult_exact_writes (n : Nat) (s1 e1 s2 e2 : Int) (X Y : Nat) (hc : X * Y < 10 ^ 34)
    (lo : -6176 ≤ e1 + e2) (hi : e1 + e2 ≤ 6111) :
    Writes («mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 X e1) (dec s2 Y e2))
      (dec (divSign s1 s2) (X * Y : Nat) (e1 + e2)) := by
  rw [div_mult_code]
  simp only [«context/1», «context/2», «context/3»]
  apply writes_ctx_get
  intro G
  have nd := ndig_le_of_lt (X * Y) 34 (by omega) hc
  simp only [«context/4», ctx_keys_struct]
  exact ctx5_writes _ _ (X * Y) (e1 + e2) [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩) nd lo
    (by omega) G

theorem div_zero_writes (D D' : Dispatcher) (hD : D.inner = some D') (s1 e1 s2 : Int) (B : Nat) (e2 : Int)
    (hB0 : 0 < B) (lo : -6176 ≤ e1 - e2) (hi : e1 - e2 ≤ 6144) :
    Writes («div/2» D (dec s1 ((0 : Nat) : Int) e1) (dec s2 B e2)) (dec (divSign s1 s2) 0 (e1 - e2)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«div/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_sign3, dec_keys_exp_sign, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  split
  · split
    · rename_i heq; simp at heq; omega
    split
    · rename_i heq; simp at heq; omega
    by_cases hs : s1 = s2 <;>
      simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
        rofe, rok_bind, bind_assoc, rpure, Int.natCast_zero,
        Erlang.erlang.«-/2_integers», «context/2», «context/3»] <;>
      apply writes_ctx_get <;> intro G <;> simp only [«context/4», ctx_keys_struct] <;>
      exact ctx5_writes D' _ 0 (e1 - e2) [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩)
        (by simp [ndig]) lo (by simp [ndig]; omega) G
  · rename_i h; simp at h

theorem divQE_mul (X B : Nat) (e1 e2 : Int) (hB0 : 0 < B) (h : X * B < 10 ^ 34) :
    divQE (X * B) B e1 e2 = (X, e1 - e2) := by
  by_cases x0 : X = 0
  · subst x0; simp [divQE]
  have hXB : X ≤ X * B := Nat.le_mul_of_pos_right X hB0
  have hBX : B ≤ X * B := Nat.le_mul_of_pos_left B (by omega)
  have hA0 : 0 < X * B := Nat.mul_pos (by omega) hB0
  obtain ⟨k1, k2, ha, hb, hadj, -, -, -, hk2⟩ := divAdj_props (X * B) B hA0 hB0 h (by omega)
  have a0 : X * B ≠ 0 := by omega
  simp only [divQE, a0, ite_false]
  rw [ha, hb, hadj]
  obtain ⟨m, hm⟩ : ∃ m : Nat, k1 + 34 = k2 + m := ⟨k1 + 34 - k2, by omega⟩
  have hC : X * B * 10 ^ k1 * 10 ^ 34 = X * 10 ^ m * (B * 10 ^ k2) := by
    have : 10 ^ k1 * 10 ^ 34 = 10 ^ k2 * 10 ^ m := by rw [← Nat.pow_add, ← Nat.pow_add, hm]
    calc X * B * 10 ^ k1 * 10 ^ 34 = X * B * (10 ^ k1 * 10 ^ 34) := by rw [Nat.mul_assoc]
      _ = X * B * (10 ^ k2 * 10 ^ m) := by rw [this]
      _ = X * 10 ^ m * (B * 10 ^ k2) := by grind
  have bpos : 0 < B * 10 ^ k2 := Nat.mul_pos hB0 (pow_pos10 _)
  rw [hC, Nat.mul_div_cancel _ bpos, Nat.mul_mod_left]
  have hadj' : (k1 : Int) - k2 + 34 = m := by omega
  rw [hadj', ite_eq_right (by omega)]
  obtain ⟨k, hk, hk2', -, -⟩ := strip_spec X m (by omega)
  have hs : strip (X * 10 ^ m) 0 = strip X m := by rw [strip_mul X (by omega) m 0]; simp
  have hK : stripK (X * 10 ^ m) ((k1 : Int) - k2) = m := by
    unfold stripK; rw [hs, hk2', hadj']; omega
  rw [hK, hs, hk2', show ((m : Int) + k - m).toNat = k by omega, ← hk]
  rw [ite_eq_left (ndig_le_of_lt X 34 (by omega) (by omega))]
  congr 1
  omega

theorem value_compare_self (s c e : Int) :
    Elixir.DecimalLaws.«value_compare/2» (dec s c e) (dec s c e) = .ok (.atom "eq") := by
  simp only [Elixir.DecimalLaws.«value_compare/2», dec_keys4, min_int, Int.min_self, Lynx.Except.ok_bind,
    Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Int.sub_self]
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, test_pow10]
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Elixir.DecimalLaws.«integer_compare/2»,
    cmp_lt, cmp_gt, Int.lt_irrefl, decide_false, boolT_false, guard_false]
  rfl

open Elixir.Decimal.DivLawsTest in
theorem div_product_tuple (s1 c1 e1 s2 c2 e2 : Int) :
    «product/2» (.tuple #[.integer s1, .integer c1, .integer e1])
      (.tuple #[.integer s2, .integer c2, .integer e2]) =
        .ok (.tuple #[.integer (s1 * s2), .integer (c1 * c2), .integer (e1 + e2)]) := rfl

theorem divSign_divSign (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    divSign (divSign s1 s2) s2 = s1 := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> decide

open Elixir.Decimal.DivLawsTest in
theorem div_mult (x y : Term) (requires : «div_mult:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_mult:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«div_mult:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨hx, hy⟩, hb⟩, hr⟩, he⟩, he2⟩ := requires
  obtain ⟨s1, X, e1, hs1, rfl⟩ := finite_spec hx
  obtain ⟨s2, Y, e2, hs2, rfl⟩ := finite_spec hy
  simp only [Erlang.erlang.«element/2»] at hb he2
  have y0 : Y ≠ 0 := by intro h; subst h; simp at hb
  rw [div_product_tuple, Lynx.Except.ok_bind] at hr he
  simp only [Erlang.erlang.«element/2»] at he
  have b1 := abs_le_spec he
  have b2 := abs_le_spec he2
  obtain ⟨s, c, e, -, r1, -, -, hp⟩ := representable_spec hr
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at hp
  obtain ⟨-, hc, -⟩ := hp
  have hc : X * Y = c := by exact_mod_cast hc
  subst hc
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  apply seq_writes
  simp only [Lynx.apply_eq, «div_mult:ensures/2», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (mult_exact_writes n s1 e1 s2 e2 X Y r1 (by omega) (by omega))
  by_cases x0 : X = 0
  · subst x0
    rw [Nat.zero_mul]
    apply writes_bind (div_zero_writes _ _ hD _ (e1 + e2) s2 Y e2 (by omega) (by omega) (by omega))
    rw [divSign_divSign s1 s2 hs1 hs2, show e1 + e2 - e2 = e1 by omega, ← Int.natCast_zero, value_compare_self,
      ofExcept_ok_bind, Erlang.erlang.«==/2_self»]
    exact writes_ok _
  · have hY : Y ≤ X * Y := Nat.le_mul_of_pos_left Y (by omega)
    apply writes_bind (div_writes _ _ hD _ (X * Y) (e1 + e2) s2 Y e2 r1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
    rw [divQE_mul X Y (e1 + e2) e2 (by omega) r1, divSign_divSign s1 s2 hs1 hs2,
      show e1 + e2 - e2 = e1 by omega, value_compare_self, ofExcept_ok_bind, Erlang.erlang.«==/2_self»]
    exact writes_ok _

end DecimalLaws
