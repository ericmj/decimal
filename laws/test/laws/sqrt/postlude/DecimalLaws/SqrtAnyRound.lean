module

public import Lynx
public import DecimalLaws.Common
public import DecimalLaws.Digits
public import DecimalLaws.AnyModel
public import DecimalLaws.SqrtAnyCheck

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Rounding a root half even to `P` digits passes `rounded_root?/3`. A root `R`
of `P + 1` digits with a sticky bit, below the exact root, rounds to within
half a unit of it (`sticky_ok`), an exact root `C` of more than `P` digits
rounds to within half a unit, a tie going to an even coefficient
(`exact_ok`), and an exact root of at most `P` digits is kept (`keep_ok`).
-/

namespace DecimalLaws

/-- The check holds when twenty times the root, at the unit of `q`, is
between the bounds: `R * 10 ^ j` is below the root and `(R + 1) * 10 ^ j`
above it. -/
theorem sticky_chk (P q R M j i : Nat) (hq : q < 10 ^ P) (hq1 : 10 ^ (P - 1) ≤ q)
    (lo : R * R * 100 ^ j < M) (hi : M < (R + 1) * (R + 1) * 100 ^ j)
    (l1 : rrLow P q * 10 ^ i ≤ 20 * R) (l2 : 20 * (R + 1) ≤ (20 * q + 10) * 10 ^ i) :
    RootOK P q (j + i) M := by
  unfold RootOK RootChk
  have p100 : 100 ^ (j + i) = 100 ^ j * (10 ^ i * 10 ^ i) := by
    rw [Nat.pow_add, ← Nat.mul_pow, show 10 * 10 = 100 from rfl]
  refine ⟨hq, Or.inr ⟨hq1, Or.inl ?_, Or.inl ?_⟩⟩
  · have a := Nat.mul_le_mul_right (100 ^ j) (Nat.mul_self_le_mul_self l1)
    calc rrLow P q * rrLow P q * 100 ^ (j + i) = rrLow P q * 10 ^ i * (rrLow P q * 10 ^ i) * 100 ^ j := by
          rw [p100]; grind
      _ ≤ 20 * R * (20 * R) * 100 ^ j := a
      _ = 400 * (R * R * 100 ^ j) := by grind
      _ < 400 * M := by generalize R * R * 100 ^ j = Z at lo ⊢; omega
  · have a := Nat.mul_le_mul_right (100 ^ j) (Nat.mul_self_le_mul_self l2)
    calc 400 * M < 400 * ((R + 1) * (R + 1) * 100 ^ j) := by
          generalize (R + 1) * (R + 1) * 100 ^ j = Z at hi ⊢; omega
      _ = 20 * (R + 1) * (20 * (R + 1)) * 100 ^ j := by grind
      _ ≤ (20 * q + 10) * 10 ^ i * ((20 * q + 10) * 10 ^ i) * 100 ^ j := a
      _ = (20 * q + 10) * (20 * q + 10) * 100 ^ (j + i) := by rw [p100]; grind

theorem incC_he_true (k g : Nat) : incC .half_even 1 k g true = decide (5 ≤ g) := by
  unfold incC
  by_cases g5 : g = 5
  · simp [g5]
  · simp only [g5, ite_false]; apply Bool.eq_iff_iff.mpr; simp; omega

theorem rndC_sticky (P R : Nat) (E : Int) (hR : ndig R = P + 1) :
    rndC P .half_even 1 R E true =
      if R / 10 + (if 5 ≤ R % 10 then 1 else 0) = 10 ^ P then
        (1, (R / 10 + (if 5 ≤ R % 10 then 1 else 0)) / 10, E + 1 + 1)
      else (1, R / 10 + (if 5 ≤ R % 10 then 1 else 0), E + 1) := by
  unfold rndC qC
  rw [hR, show P + 1 - P = 1 by omega]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.pow_one, Nat.div_one, Bool.true_or, incC_he_true,
    decide_eq_true_eq]
  rfl

/-- A root of `P + 1` digits below the exact root, with a sticky bit, rounded
half even to `P` digits. -/
theorem sticky_ok (P R : Nat) (E : Int) (hP : 1 ≤ P) (hR : ndig R = P + 1) (j M : Nat)
    (lo : R * R * 100 ^ j < M) (hi : M < (R + 1) * (R + 1) * 100 ^ j) :
    ∃ i : Nat, rndC P .half_even 1 R E true = (1, (rndC P .half_even 1 R E true).2.1, E + i) ∧
      1 ≤ (rndC P .half_even 1 R E true).2.1 ∧ RootOK P (rndC P .half_even 1 R E true).2.1 (j + i) M := by
  have R1 : 1 ≤ R := one_le_of_ndig hP (by omega)
  have Rlo := ndig_le R R1
  have Rhi := ndig_lt R
  rw [hR, Nat.add_sub_cancel] at Rlo
  rw [hR] at Rhi
  have e10 := pow_pred_mul P hP
  have e11 : 10 ^ (P + 1) = 10 ^ P * 10 := by rw [Nat.pow_succ]
  rw [e11, e10] at Rhi
  rw [e10] at Rlo
  have hT1 : 10 ^ (P - 1) = 10 ^ (P - 1) := rfl
  generalize hT : 10 ^ (P - 1) = T at e10 Rlo Rhi ⊢
  have T1 : 1 ≤ T := by rw [← hT]; exact Nat.one_le_pow _ _ (by omega)
  have lowT : ∀ q : Nat, rrLow P q = if q = T then 20 * q - 1 else 20 * q - 10 := by
    intro q; unfold rrLow; rw [hT]
  have hq10 : 10 ^ P = T * 10 := e10
  by_cases g5 : 5 ≤ R % 10
  · by_cases top : R / 10 + 1 = T * 10
    · have hv : rndC P .half_even 1 R E true = (1, T, E + (2 : Nat)) := by
        rw [rndC_sticky P R E hR, e10, ite_t g5, ite_t top]
        simp only [Prod.mk.injEq]
        refine ⟨trivial, by omega, by push_cast; omega⟩
      refine ⟨2, by rw [hv], by rw [hv]; show 1 ≤ T; omega, ?_⟩
      rw [hv]
      show RootOK P T (j + 2) M
      apply sticky_chk P T R M j 2 (by rw [hq10]; omega) (by rw [hT]; omega) lo hi
      · rw [lowT, ite_t rfl]; simp only [show (10 : Nat) ^ 2 = 100 from rfl]; omega
      · simp only [show (10 : Nat) ^ 2 = 100 from rfl]; omega
    · have hv : rndC P .half_even 1 R E true = (1, R / 10 + 1, E + (1 : Nat)) := by
        rw [rndC_sticky P R E hR, e10, ite_t g5, ite_f top]
        simp only [Prod.mk.injEq]
        refine ⟨trivial, trivial, by push_cast; omega⟩
      refine ⟨1, by rw [hv], by rw [hv]; show 1 ≤ R / 10 + 1; omega, ?_⟩
      rw [hv]
      show RootOK P (R / 10 + 1) (j + 1) M
      apply sticky_chk P (R / 10 + 1) R M j 1 (by rw [hq10]; omega) (by rw [hT]; omega) lo hi
      · rw [lowT, ite_f (by omega)]; simp only [Nat.pow_one]; omega
      · simp only [Nat.pow_one]; omega
  · have hv : rndC P .half_even 1 R E true = (1, R / 10, E + (1 : Nat)) := by
      rw [rndC_sticky P R E hR, e10, ite_f g5, Nat.add_zero, ite_f (by omega : ¬ R / 10 = T * 10)]
      simp only [Prod.mk.injEq]
      refine ⟨trivial, trivial, by push_cast; omega⟩
    refine ⟨1, by rw [hv], by rw [hv]; show 1 ≤ R / 10; omega, ?_⟩
    rw [hv]
    show RootOK P (R / 10) (j + 1) M
    apply sticky_chk P (R / 10) R M j 1 (by rw [hq10]; omega) (by rw [hT]; omega) lo hi
    · rw [lowT]; simp only [Nat.pow_one]; split <;> omega
    · simp only [Nat.pow_one]; omega

/-- The check holds when twenty times the exact root `C`, at the unit of `q`,
is between the bounds. -/
theorem exact_chk (P q C j : Nat) (hq : q < 10 ^ P) (hq1 : 10 ^ (P - 1) ≤ q)
    (l : rrLow P q * 10 ^ j < 20 * C ∨ (rrLow P q * 10 ^ j = 20 * C ∧ (q = 10 ^ (P - 1) ∨ q % 2 = 0)))
    (h : 20 * C < (20 * q + 10) * 10 ^ j ∨ (20 * C = (20 * q + 10) * 10 ^ j ∧ q % 2 = 0)) :
    RootOK P q j (C * C) := by
  unfold RootOK RootChk
  have sq : ∀ A : Nat, A * A * 100 ^ j = A * 10 ^ j * (A * 10 ^ j) := by
    intro A; rw [show (100 : Nat) = 10 * 10 from rfl, Nat.mul_pow]; grind
  have v : 400 * (C * C) = 20 * C * (20 * C) := by grind
  rw [sq, v, sq]
  refine ⟨hq, Or.inr ⟨hq1, ?_, ?_⟩⟩
  · rcases l with l | ⟨l, t⟩
    · exact Or.inl (Nat.mul_self_lt_mul_self l)
    · exact Or.inr ⟨by rw [l], t⟩
  · rcases h with h | ⟨h, t⟩
    · exact Or.inl (Nat.mul_self_lt_mul_self h)
    · exact Or.inr ⟨by rw [h], t⟩

/-- An exact root of more than `P` digits rounded half even to `P` digits. -/
theorem exact_ok (P C : Nat) (F : Int) (hP : 1 ≤ P) (hC : P < ndig C) :
    ∃ j : Nat, rndL P .half_even 1 C F = (1, (rndL P .half_even 1 C F).2.1, F + j) ∧
      1 ≤ (rndL P .half_even 1 C F).2.1 ∧ RootOK P (rndL P .half_even 1 C F).2.1 j (C * C) := by
  have C1 := one_le_of_ndig hP hC
  have Clo := ndig_le C C1
  have Chi := ndig_lt C
  obtain ⟨d, hd⟩ : ∃ d : Nat, ndig C - P = d := ⟨_, rfl⟩
  have d1 : 1 ≤ d := by omega
  have e1 : 10 ^ (ndig C - 1) = 10 ^ (P - 1) * 10 ^ d := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : 10 ^ ndig C = 10 ^ P * 10 ^ d := by rw [← Nat.pow_add]; congr 1; omega
  have e10 := pow_pred_mul P hP
  rw [e1] at Clo
  rw [e2] at Chi
  have pU : 0 < 10 ^ d := Nat.pow_pos (by omega)
  have U10 : 10 ≤ 10 ^ d := by
    calc 10 = 10 ^ 1 := rfl
      _ ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) d1
  have kl : 10 ^ (P - 1) ≤ C / 10 ^ d := (Nat.le_div_iff_mul_le pU).mpr Clo
  have kh : C / 10 ^ d < 10 ^ P := (Nat.div_lt_iff_lt_mul pU).mpr Chi
  have dm := Nat.div_add_mod C (10 ^ d)
  have ml := Nat.mod_lt C pU
  unfold rndL
  rw [ite_t hC, hd, e10]
  generalize hT : 10 ^ (P - 1) = T at e10 kl Clo
  generalize hU : 10 ^ d = U at pU U10 kl kh dm ml Chi
  generalize hk : C / U = k at kl kh dm
  generalize hr : C % U = r at dm ml
  rw [e10] at kh Chi
  have hpU : 10 ^ (d + 1) = U * 10 := by rw [Nat.pow_succ, hU]
  have T1 : 1 ≤ T := by rw [← hT]; exact Nat.one_le_pow _ _ (by omega)
  -- Twenty times the root against multiples of the unit, with `U * k` and
  -- `T * U` as atoms.
  have m20 : ∀ a b : Nat, a + b = 20 * k → a * U + b * U = 20 * (U * k) := by
    intro a b h; rw [← Nat.add_mul, h]; grind
  have mY : 10 * (T * U) = (k + 1) * U → (k + 1) * U = U * k + U := by intro _; grind
  generalize hX : U * k = X at dm m20
  unfold incL
  by_cases inc : (decide (U < 2 * r) || (decide (2 * r = U) && decide (k % 2 = 1))) = true
  · simp only [inc, ite_true]
    have i2 : U ≤ 2 * r := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at inc; omega
    have iodd : 2 * r = U → k % 2 = 1 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at inc; omega
    by_cases top : k + 1 = T * 10
    · have qv : (k + 1) / 10 = T := by omega
      rw [ite_t top, qv, show F + (d : Int) + 1 = F + ((d + 1 : Nat) : Int) by push_cast; omega]
      refine ⟨d + 1, rfl, by show 1 ≤ T; omega, ?_⟩
      show RootOK P T (d + 1) (C * C)
      have kU : (k + 1) * U = X + U := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, hX]
      have Y : (k + 1) * U = 10 * (T * U) := by rw [top]; grind
      have m1 : (20 * T - 1) * (U * 10) + U * 10 = 200 * (T * U) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]; grind
      have m2 : (20 * T + 10) * (U * 10) = 200 * (T * U) + 100 * U := by grind
      apply exact_chk P T C (d + 1) (by rw [e10, ← hT]; omega) (by rw [hT]; omega) _ _
      · rw [hpU]
        unfold rrLow
        rw [hT, ite_t rfl]
        by_cases tie : 2 * r = U
        · exact Or.inr ⟨by omega, Or.inl rfl⟩
        · exact Or.inl (by omega)
      · rw [hpU, m2]
        exact Or.inl (by omega)
    · rw [ite_f top]
      refine ⟨d, rfl, by show 1 ≤ k + 1; omega, ?_⟩
      show RootOK P (k + 1) d (C * C)
      have m3 : (20 * (k + 1) - 10) * U + 10 * U = 20 * X + 20 * U := by
        rw [← hX, ← Nat.add_mul, show 20 * (k + 1) - 10 + 10 = 20 * k + 20 by omega]; grind
      have m4 : (20 * (k + 1) + 10) * U = 20 * X + 30 * U := by rw [← hX]; grind
      apply exact_chk P (k + 1) C d (by rw [e10]; omega) (by rw [hT]; omega) _ _
      · unfold rrLow
        rw [hT, ite_f (by omega), hU]
        by_cases tie : 2 * r = U
        · exact Or.inr ⟨by omega, Or.inr (by have := iodd tie; omega)⟩
        · exact Or.inl (by omega)
      · rw [hU, m4]
        exact Or.inl (by omega)
  · simp only [inc, Bool.false_eq_true, ite_false]
    have i2 : 2 * r ≤ U := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at inc; omega
    have ieven : 2 * r = U → k % 2 = 0 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at inc; omega
    rw [ite_f (by omega : ¬ k + 0 = T * 10)]
    refine ⟨d, rfl, by show 1 ≤ k + 0; omega, ?_⟩
    show RootOK P (k + 0) d (C * C)
    rw [Nat.add_zero]
    have m5 : (20 * k - 1) * U + U = 20 * X := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), ← hX]; grind
    have m6 : (20 * k + 10) * U = 20 * X + 10 * U := by rw [← hX]; grind
    apply exact_chk P k C d (by rw [e10]; omega) (by rw [hT]; omega) _ _
    · left
      rw [hU]
      have l : rrLow P k ≤ 20 * k - 1 := by unfold rrLow; split <;> omega
      have l2 : rrLow P k * U ≤ (20 * k - 1) * U := Nat.mul_le_mul_right _ l
      omega
    · rw [hU, m6]
      by_cases tie : 2 * r = U
      · exact Or.inr ⟨by omega, ieven tie⟩
      · exact Or.inl (by omega)

/-- An exact root of at most `P` digits, kept. -/
theorem keep_ok (P C : Nat) (hC : ndig C ≤ P) : RootOK P C 0 (C * C) := by
  unfold RootOK RootChk
  have := ndig_lt C
  refine ⟨Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hC), Or.inl ?_⟩
  simp only [Nat.pow_zero, Nat.mul_one]
  grind

end DecimalLaws
