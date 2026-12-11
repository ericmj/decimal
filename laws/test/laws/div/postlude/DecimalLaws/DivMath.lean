module

public import Lynx
public import DecimalLaws.Digits
public import DecimalLaws.Strip
public import DecimalLaws.DivCalc
public import DecimalLaws.DivRound
public import DecimalLaws.DivRun

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
The quotient `divQE` models is within half a unit in its last place of the
exact quotient, and has 34 digits unless it is exact. `DivGood` states this
with the operands' coefficients scaled by `10 ^ k1` and `10 ^ k2` and the
quotient's by `10 ^ t`, so that every value is a natural number.
-/

namespace DecimalLaws

/-- The power of ten that rounding a 35-digit coefficient divides it by. -/
def rt (C : Nat) : Nat := if rinc C = 10 ^ 34 then 2 else 1

theorem rc_rt (C : Nat) : rc C = (rt C : Int) - 1 := by
  unfold rc rt; split <;> omega

theorem rq_mul (C : Nat) : rq C * 10 ^ rt C = 10 * rinc C := by
  unfold rq rt
  split
  · rename_i h; rw [h]
  · rw [Nat.pow_one, Nat.mul_comm]

theorem rq_bounds (C : Nat) (h1 : 10 ^ 34 ≤ C) (h2 : C < 10 ^ 35) : 10 ^ 33 ≤ rq C ∧ rq C < 10 ^ 34 := by
  have a := rinc_ge C
  have b := rinc_le C
  unfold rq
  split
  · rename_i h; rw [h]; decide
  · omega

theorem round_err (C b r : Nat) (hr : r < b) :
    2 * (10 * rinc C * b) ≤ 2 * (C * b + r) + 10 * b ∧ 2 * (C * b + r) ≤ 2 * (10 * rinc C * b) + 10 * b := by
  have hC := Nat.div_add_mod C 10
  have hg : C % 10 < 10 := Nat.mod_lt _ (by omega)
  unfold rinc
  generalize C / 10 = q at *
  generalize C % 10 = g at *
  subst hC
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> constructor <;> grind

/-- The quotient `Q * 10 ^ E` of `A * 10 ^ e1` by `B * 10 ^ e2` is correctly rounded to 34
digits: scaled by powers of ten into naturals, it is within half a unit in its last place,
and has 34 digits unless exact. -/
def DivGood (A : Nat) (e1 : Int) (B : Nat) (e2 : Int) (Q : Nat) (E : Int) : Prop :=
  Q < 10 ^ 34 ∧ ∃ k1 k2 t : Nat, E + k1 + 34 = e1 - e2 + k2 + t ∧
    2 * (Q * (B * 10 ^ k2) * 10 ^ t) ≤ 2 * (A * 10 ^ k1 * 10 ^ 34) + B * 10 ^ k2 * 10 ^ t ∧
    2 * (A * 10 ^ k1 * 10 ^ 34) ≤ 2 * (Q * (B * 10 ^ k2) * 10 ^ t) + B * 10 ^ k2 * 10 ^ t ∧
    (Q * (B * 10 ^ k2) * 10 ^ t = A * 10 ^ k1 * 10 ^ 34 ∨ 10 ^ 33 ≤ Q)

/-- Rounding `C * b + r`, with `r < b`, at a 35-digit `C` is correctly rounded. -/
theorem round_good (C b r : Nat) (hr : r < b) (K : Nat) :
    2 * (rq C * b * 10 ^ (rt C + K)) ≤ 2 * ((C * b + r) * 10 ^ K) + b * 10 ^ (rt C + K) ∧
    2 * ((C * b + r) * 10 ^ K) ≤ 2 * (rq C * b * 10 ^ (rt C + K)) + b * 10 ^ (rt C + K) := by
  have m := rq_mul C
  have e := round_err C b r hr
  have t1 : 10 ≤ 10 ^ rt C := by unfold rt; split <;> decide
  have pk : 0 < 10 ^ K := Nat.pos_of_ne_zero (by simp)
  have s1 : rq C * b * 10 ^ (rt C + K) = 10 * rinc C * b * 10 ^ K := by
    rw [Nat.pow_add, ← m]; grind
  have s2 : 10 * b * 10 ^ K ≤ b * 10 ^ (rt C + K) := by
    rw [Nat.pow_add]
    have := Nat.mul_le_mul_left b t1
    have := Nat.mul_le_mul_right (10 ^ K) this
    grind
  rw [s1]
  generalize 10 * rinc C * b = X at *
  generalize C * b + r = Y at *
  constructor
  · have := Nat.mul_le_mul_right (10 ^ K) e.1
    simp only [Nat.add_mul, Nat.mul_assoc] at this s2 ⊢
    omega
  · have := Nat.mul_le_mul_right (10 ^ K) e.2
    simp only [Nat.add_mul, Nat.mul_assoc] at this s2 ⊢
    omega

/-- An exact quotient with its trailing zeros dropped, down to a non-negative exponent. -/
theorem exact_parts (C : Nat) (adj : Int) (pos : 0 < C) (nn : 0 ≤ adj + 34) :
    (strip C 0).1 * 10 ^ ((strip C 0).2 - stripK C adj).toNat * 10 ^ (stripK C adj).toNat = C ∧
      0 ≤ stripK C adj ∧ stripK C adj ≤ adj + 34 := by
  obtain ⟨k0, hk0, hk0e, -, -⟩ := strip_spec C 0 pos
  have hK : stripK C adj = min (strip C 0).2 (adj + 34) := rfl
  generalize stripK C adj = K at *
  generalize (strip C 0).1 = st at *
  generalize (strip C 0).2 = z at *
  subst hk0e
  refine ⟨?_, by omega, by omega⟩
  rw [Nat.mul_assoc, ← Nat.pow_add, show (0 + (k0 : Int) - K).toNat + K.toNat = k0 by omega, hk0]

theorem divQE_good (A B : Nat) (e1 e2 : Int) (hA : A < 10 ^ 34) (hB0 : 0 < B) (hB : B < 10 ^ 34) :
    DivGood A e1 B e2 (divQE A B e1 e2).1 (divQE A B e1 e2).2 := by
  by_cases a0 : A = 0
  · subst a0
    have q : divQE 0 B e1 e2 = (0, e1 - e2) := by simp [divQE]
    rw [q]
    refine ⟨by simp, 0, 0, 34, by simp, by simp, by simp, Or.inl (by simp)⟩
  obtain ⟨k1, k2, ha, hb, hadj, hba, hab, hk1, hk2⟩ := divAdj_props A B (by omega) hB0 hA hB
  have q : divQE A B e1 e2 = (let a := (divAdj A B).1
      let b := (divAdj A B).2.1
      let adj := (divAdj A B).2.2
      let C := a * 10 ^ 34 / b
      let E0 := e1 - e2 - (adj + 34)
      if a * 10 ^ 34 % b ≠ 0 ∨ adj + 34 < 0 then (rq C, E0 + 1 + rc C)
      else
        let c := (strip C 0).1 * 10 ^ ((strip C 0).2 - stripK C adj).toNat
        if ndig c ≤ 34 then (c, E0 + stripK C adj) else (rq c, E0 + stripK C adj + 1 + rc c)) := by
    simp only [divQE, a0, ite_false]
  rw [q]
  simp only
  have bpos : 0 < (divAdj A B).2.1 := by rw [hb]; exact Nat.mul_pos hB0 (Nat.pos_of_ne_zero (by simp))
  generalize (divAdj A B).1 = a at *
  generalize (divAdj A B).2.1 = b at *
  generalize (divAdj A B).2.2 = adj at *
  obtain ⟨hC1, hC2, nd35⟩ := quot_digits a b bpos hba hab
  have hdm := Nat.div_add_mod (a * 10 ^ 34) b
  have hrb : a * 10 ^ 34 % b < b := Nat.mod_lt _ bpos
  generalize a * 10 ^ 34 / b = C at *
  generalize a * 10 ^ 34 % b = r at *
  have hCb : a * 10 ^ 34 = C * b + r := by rw [← hdm, Nat.mul_comm]
  by_cases cnd : r ≠ 0 ∨ adj + 34 < 0
  · rw [ite_eq_left cnd]
    have g := round_good C b r hrb 0
    rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at g
    have qb := rq_bounds C hC1 hC2
    have ct := rc_rt C
    generalize rq C = Q at *
    generalize rc C = rcC at *
    generalize rt C = T at *
    rw [← hCb] at g
    refine ⟨qb.2, k1, k2, T, by omega, ?_, ?_, Or.inr qb.1⟩
    · rw [← hb, ← ha]; exact g.1
    · rw [← hb, ← ha]; exact g.2
  rw [ite_eq_right cnd]
  have r0 : r = 0 := by omega
  have nn : 0 ≤ adj + 34 := by omega
  subst r0
  obtain ⟨hc, K0, K1⟩ := exact_parts C adj (by omega) nn
  generalize (strip C 0).1 * 10 ^ ((strip C 0).2 - stripK C adj).toNat = c at *
  generalize stripK C adj = K at *
  obtain ⟨j, rfl⟩ : ∃ j : Nat, K = j := ⟨K.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hc
  have ex' : c * b * 10 ^ j = a * 10 ^ 34 := by rw [hCb, ← hc]; grind
  have cle : c ≤ C := by rw [← hc]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by simp))
  by_cases fits : ndig c ≤ 34
  · rw [ite_eq_left fits]
    refine ⟨(lt_pow_iff c 34 ?_).mpr fits, k1, k2, j, by omega, ?_, ?_, ?_⟩
    · by_cases c0 : c = 0
      · subst c0; simp at hc; omega
      · omega
    · rw [← hb, ← ha, ex']; omega
    · rw [← hb, ← ha, ex']; omega
    · left; rw [← hb, ← ha, ex']
  · rw [ite_eq_right fits]
    have n35 : ndig c = 35 := by
      have := ndig_le_of_lt c 35 (by omega) (by omega)
      omega
    have c0 : c ≠ 0 := by intro h; subst h; simp [ndig] at n35
    have c1 : 10 ^ 34 ≤ c := by
      have := ndig_le c (by omega)
      rw [n35] at this; exact this
    have c2 : c < 10 ^ 35 := by have := ndig_lt c; rw [n35] at this; exact this
    have g := round_good c (b * 10 ^ j) 0 (Nat.mul_pos bpos (Nat.pos_of_ne_zero (by simp))) j
    have qb := rq_bounds c c1 c2
    have ct := rc_rt c
    generalize rq c = Q at *
    generalize rc c = rcC at *
    generalize rt c = T at *
    have e1' : (c * (b * 10 ^ j) + 0) * 10 ^ j = a * 10 ^ 34 * 10 ^ j := by rw [← ex']; grind
    have e2' : Q * (b * 10 ^ j) * 10 ^ (T + j) = Q * b * 10 ^ (T + j) * 10 ^ j := by grind
    have e3' : b * 10 ^ j * 10 ^ (T + j) = b * 10 ^ (T + j) * 10 ^ j := by grind
    rw [e1', e2', e3'] at g
    have pj : 0 < 10 ^ j := Nat.pos_of_ne_zero (by simp)
    refine ⟨qb.2, k1, k2, T + j, by omega, ?_, ?_, Or.inr qb.1⟩
    · rw [← hb, ← ha]
      apply Nat.le_of_mul_le_mul_right _ pj
      simp only [Nat.add_mul, Nat.mul_assoc] at g ⊢
      omega
    · rw [← hb, ← ha]
      apply Nat.le_of_mul_le_mul_right _ pj
      simp only [Nat.add_mul, Nat.mul_assoc] at g ⊢
      omega

end DecimalLaws
