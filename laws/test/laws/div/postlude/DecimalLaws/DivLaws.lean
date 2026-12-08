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

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The law of `Decimal.div/2`: from the fresh process dictionary, which it leaves
good, `div/2` returns `divQE` (`div_writes`), which is correctly rounded
(`divQE_good`), and `correctly_divided?/3` holds of any correctly rounded
quotient (`cd_true`).
-/

namespace DecimalLaws

open Elixir.Decimal.DivLawsTest

theorem cd_core (Q A B k1 k2 t u v w n c : Nat) (hE : w + v + k1 + c = u + n + k2 + t)
    (h1 : 2 * (Q * (B * 10 ^ k2) * 10 ^ t) ≤ 2 * (A * 10 ^ k1 * 10 ^ c) + B * 10 ^ k2 * 10 ^ t)
    (h2 : 2 * (A * 10 ^ k1 * 10 ^ c) ≤ 2 * (Q * (B * 10 ^ k2) * 10 ^ t) + B * 10 ^ k2 * 10 ^ t) :
    2 * (Q * B * 10 ^ w * 10 ^ v) ≤ 2 * (A * 10 ^ u * 10 ^ n) + 10 ^ w * B * 10 ^ v ∧
    2 * (A * 10 ^ u * 10 ^ n) ≤ 2 * (Q * B * 10 ^ w * 10 ^ v) + 10 ^ w * B * 10 ^ v := by
  have hp : 10 ^ w * 10 ^ v * 10 ^ k1 * 10 ^ c = 10 ^ u * 10 ^ n * 10 ^ k2 * 10 ^ t := by
    simp only [← Nat.pow_add]; rw [hE]
  have pM : 0 < 10 ^ k1 * 10 ^ c * 10 ^ k2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  generalize 10 ^ w = W at *
  generalize 10 ^ v = V at *
  generalize 10 ^ k1 = K1 at *
  generalize 10 ^ k2 = K2 at *
  generalize 10 ^ c = Cc at *
  generalize 10 ^ u = U at *
  generalize 10 ^ n = N at *
  generalize 10 ^ t = T at *
  have eX : Q * B * W * V * (K1 * Cc * K2) = Q * (B * K2) * T * (U * N * K2) := by grind
  have eY : A * U * N * (K1 * Cc * K2) = A * K1 * Cc * (U * N * K2) := by grind
  have eU : W * B * V * (K1 * Cc * K2) = B * K2 * T * (U * N * K2) := by grind
  have m1 := Nat.mul_le_mul_right (U * N * K2) h1
  have m2 := Nat.mul_le_mul_right (U * N * K2) h2
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pM
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2, eX, eY, eU]
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2] at m1
    omega
  · apply Nat.le_of_mul_le_mul_right _ pM
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2, eX, eY, eU]
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2] at m2
    omega

theorem cd_exact (Q A B k1 k2 t u v w n c : Nat) (hE : w + v + k1 + c = u + n + k2 + t)
    (hx : Q * (B * 10 ^ k2) * 10 ^ t = A * 10 ^ k1 * 10 ^ c) :
    Q * B * 10 ^ w * 10 ^ v = A * 10 ^ u * 10 ^ n := by
  have hp : 10 ^ w * 10 ^ v * 10 ^ k1 * 10 ^ c = 10 ^ u * 10 ^ n * 10 ^ k2 * 10 ^ t := by
    simp only [← Nat.pow_add]; rw [hE]
  have pM : 0 < 10 ^ k1 * 10 ^ c * 10 ^ k2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  generalize 10 ^ w = W at *
  generalize 10 ^ v = V at *
  generalize 10 ^ k1 = K1 at *
  generalize 10 ^ k2 = K2 at *
  generalize 10 ^ c = Cc at *
  generalize 10 ^ u = U at *
  generalize 10 ^ n = N at *
  generalize 10 ^ t = T at *
  apply Nat.eq_of_mul_eq_mul_right pM
  have eX : Q * B * W * V * (K1 * Cc * K2) = Q * (B * K2) * T * (U * N * K2) := by grind
  have eY : A * U * N * (K1 * Cc * K2) = A * K1 * Cc * (U * N * K2) := by grind
  rw [eX, eY, hx]

theorem signed_spec (s c e b : Int) (h : b ≤ e) :
    «signed/2» (dec s c e) (.integer b) = .ok (.integer (s * c * 10 ^ (e - b).toNat)) := by
  obtain ⟨j, hj⟩ : ∃ j : Nat, e - b = j := ⟨(e - b).toNat, by omega⟩
  simp [«signed/2», dec_keys4, hj, test_pow10]

theorem cd_true (sq : Int) (Q : Nat) (E s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hsq : sq = divSign s1 s2)
    (good : DivGood A e1 B e2 Q E) :
    «correctly_divided?/3» (dec sq Q E) (dec s1 A e1) (dec s2 B e2) = .ok Term.true := by
  obtain ⟨hQ, k1, k2, t, hE, h1, h2, hx⟩ := good
  simp only [«correctly_divided?/3», dec_keys_coef, dec_keys_exp, Lynx.Except.ok_bind, min_int,
    Lynx.Except.pure_eq_ok]
  generalize hm : min (min (min E e1) e2) 0 = m
  obtain ⟨u, hu⟩ : ∃ u : Nat, e1 - m = u := ⟨(e1 - m).toNat, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : Nat, e2 - m = v := ⟨(e2 - m).toNat, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : Nat, E - m = w := ⟨(E - m).toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : Nat, -m = n := ⟨(-m).toNat, by omega⟩
  rw [signed_spec _ _ _ _ (by omega), signed_spec _ _ _ _ (by omega), signed_spec _ _ _ _ (by omega)]
  simp only [hu, hv, hw, Int.toNat_natCast, Erlang.erlang.«-/1_integer», hn, test_pow10,
    Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«abs/1»,
    cmp_lt, cmp_le, cmp_eq, cmp_ge, andAlso_bool, orElse_bool]
  have hN : w + v + k1 + 34 = u + n + k2 + t := by omega
  have core := cd_core Q A B k1 k2 t u v w n 34 hN h1 h2
  have e1' : sq * (Q : Int) * 10 ^ w * (s2 * (B : Int) * 10 ^ v) - s1 * (A : Int) * 10 ^ u * 10 ^ n =
      s1 * (((Q * B * 10 ^ w * 10 ^ v : Nat) : Int) - ((A * 10 ^ u * 10 ^ n : Nat) : Int)) := by
    subst hsq
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp [divSign] <;> push_cast <;> grind
  have e2' : (s2 * (B : Int) * 10 ^ v).natAbs = B * 10 ^ v := by
    rcases hs2 with rfl | rfl <;> simp [Int.natAbs_mul, Int.natAbs_pow]
  have e3' : (s1 * (((Q * B * 10 ^ w * 10 ^ v : Nat) : Int) - ((A * 10 ^ u * 10 ^ n : Nat) : Int))).natAbs =
      (((Q * B * 10 ^ w * 10 ^ v : Nat) : Int) - ((A * 10 ^ u * 10 ^ n : Nat) : Int)).natAbs := by
    rcases hs1 with rfl | rfl <;> simp
  have e4' : (10 : Int) ^ w * ((B * 10 ^ v : Nat) : Int) = ((10 ^ w * B * 10 ^ v : Nat) : Int) := by
    push_cast; grind
  rw [e1', e2', e3', e4']
  have hx' : Q * B * 10 ^ w * 10 ^ v = A * 10 ^ u * 10 ^ n ∨ 10 ^ 33 ≤ Q := by
    rcases hx with hx | hx
    · exact Or.inl (cd_exact Q A B k1 k2 t u v w n 34 hN hx)
    · exact Or.inr hx
  generalize Q * B * 10 ^ w * 10 ^ v = X at *
  generalize A * 10 ^ u * 10 ^ n = Y at *
  generalize 10 ^ w * B * 10 ^ v = U at *
  have d1 : decide ((Q : Int) < 10000000000000000000000000000000000) = true := by simp; omega
  have d2 : decide (2 * (((X : Int) - (Y : Int)).natAbs : Int) ≤ (U : Int)) = true := by simp; omega
  have d3 : (decide (2 * (((X : Int) - (Y : Int)).natAbs : Int) = 0) ||
      decide ((1000000000000000000000000000000000 : Int) ≤ Q)) = true := by
    rcases hx' with h | h
    · subst h; simp
    · simp; omega
  rw [d1, d2, d3]
  rfl

theorem abs_le_spec {i : Int} (h : (do
      let a ← Erlang.erlang.«abs/1» (.integer i)
      Erlang.erlang.«=</2» a (.integer 3000)) = Except.ok Term.true) : -3000 ≤ i ∧ i ≤ 3000 := by
  simp only [Erlang.erlang.«abs/1», Lynx.Except.ok_bind, cmp_le] at h
  by_cases c : ((i.natAbs : Nat) : Int) ≤ 3000
  · omega
  · simp [c, boolT] at h

theorem div_req {x y : Term} (h : «div_rounded:requires/2» x y = .ok Term.true) :
    ∃ s1 : Int, ∃ A : Nat, ∃ e1 s2 : Int, ∃ B : Nat, ∃ e2 : Int, (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧
      A < 10 ^ 34 ∧ 0 < B ∧ B < 10 ^ 34 ∧ -3000 ≤ e1 ∧ e1 ≤ 3000 ∧ -3000 ≤ e2 ∧ e2 ≤ 3000 ∧
      x = .tuple #[.integer s1, .integer A, .integer e1] ∧ y = .tuple #[.integer s2, .integer B, .integer e2] := by
  simp only [«div_rounded:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨⟨⟨rx, ry⟩, hb⟩, he1⟩, he2⟩ := h
  obtain ⟨s1, A, e1, hs1, hA, -, -, rfl⟩ := representable_spec rx
  obtain ⟨s2, B, e2, hs2, hB, -, -, rfl⟩ := representable_spec ry
  simp only [Erlang.erlang.«element/2»] at hb he1 he2
  have b0 : B ≠ 0 := by intro h; subst h; simp at hb
  have := abs_le_spec he1
  have := abs_le_spec he2
  exact ⟨s1, A, e1, s2, B, e2, hs1, hs2, hA, by omega, hB, by omega, by omega, by omega, by omega, rfl, rfl⟩

theorem div_rounded (x y : Term) (requires : «div_rounded:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_rounded:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s1, A, e1, s2, B, e2, hs1, hs2, hA, hB0, hB, l1, u1, l2, u2, rfl, rfl⟩ := div_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  have w := div_writes _ _ hD s1 A e1 s2 B e2 hA hB0 hB l1 u1 l2 u2
  have good := divQE_good A B e1 e2 hA hB0 hB
  obtain ⟨Q, E, hQE⟩ : ∃ Q E, divQE A B e1 e2 = (Q, E) := ⟨_, _, rfl⟩
  rw [hQE] at w good
  apply seq_writes
  simp only [Lynx.apply_eq, «div_rounded:ensures/2», decimal_tuple,
    ofExcept_ok_bind, bind_assoc]
  apply writes_bind w
  rw [cd_true _ Q E s1 A e1 s2 B e2 hs1 hs2 rfl good]
  exact writes_ok _

end DecimalLaws
