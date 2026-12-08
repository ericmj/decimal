module

public import Lynx
public import DecimalLaws.PrecDivCode
public import DecimalLaws.PrecDivSpec

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
What `div/2` returns has the value of `divided_to/4`: both round the same
division scaled by different powers of ten (`divQ_any`), and an exact
quotient whose trailing zeros `div_calc/4` strips is the rounded quotient with
fewer zeros (`divCode_same`).
-/

namespace DecimalLaws

/-- Two scalings of the dividend that keep at least `P` quotient digits round the same. -/
theorem divQ_any (P : Nat) (m : Mode) (s : Int) (A B : Nat) (X : Int) (hB : 0 < B) (j1 j2 : Nat)
    (h1 : 1 ≤ A * 10 ^ j1 / B) (p1 : P ≤ ndig (A * 10 ^ j1 / B))
    (h2 : 1 ≤ A * 10 ^ j2 / B) (p2 : P ≤ ndig (A * 10 ^ j2 / B)) :
    divQ P m s (A * 10 ^ j1) B (X - j1) = divQ P m s (A * 10 ^ j2) B (X - j2) := by
  have step : ∀ i k : Nat, 1 ≤ A * 10 ^ i / B → P ≤ ndig (A * 10 ^ i / B) →
      divQ P m s (A * 10 ^ (i + k)) B (X - (i + k : Nat)) = divQ P m s (A * 10 ^ i) B (X - i) := by
    intro i k hi pi
    have := divQ_iter P m s (A * 10 ^ i) B (X - i) hB hi pi k
    rw [Nat.mul_assoc, ← Nat.pow_add] at this
    rw [← this]; congr 1; push_cast; omega
  by_cases le : j1 ≤ j2
  · have := step j1 (j2 - j1) h1 p1
    rw [show j1 + (j2 - j1) = j2 by omega] at this
    exact this.symm
  · have := step j2 (j1 - j2) h2 p2
    rw [show j2 + (j1 - j2) = j1 by omega] at this
    exact this

/-- A decimal with fewer than `10 ^ P` coefficient and the adjusted exponent and value of `L`. -/
def SameAs (P : Nat) (R L : Int × Nat × Int) : Prop :=
  R.1 = L.1 ∧ R.2.1 < 10 ^ P ∧ R.2.2 + ndig R.2.1 = L.2.2 + ndig L.2.1 ∧
    R.2.1 * 10 ^ (R.2.2 - min R.2.2 L.2.2).toNat = L.2.1 * 10 ^ (L.2.2 - min R.2.2 L.2.2).toNat

theorem sameAs_self (P : Nat) (L : Int × Nat × Int) (h : L.2.1 < 10 ^ P) : SameAs P L L :=
  ⟨rfl, h, rfl, rfl⟩

theorem divCode_same (P : Nat) (m : Mode) (s : Int) (A B : Nat) (e1 e2 : Int) (hP : 1 ≤ P) (hA : 0 < A)
    (hB : 0 < B) :
    SameAs P (divCode P m s A B e1 e2)
      (divQ P m s (A * 10 ^ divScale P A B) B (e1 - e2 - divScale P A B)) := by
  obtain ⟨k1, k2, ha, hb, hadj, hba, hab⟩ := divAdjP_props A B hA hB
  have bpos : 0 < (divAdjP A B).2.1 := by rw [hb]; exact Nat.mul_pos hB (Nat.pos_of_ne_zero (by simp))
  have nd := quot_digitsP _ _ P bpos hba hab
  have big := divScale_big P A B hA hB
  have pk2 := pow10_posA k2
  -- the division `div/2` rounds is the one `divided_to/4` rounds
  have canon : divQ P m s ((divAdjP A B).1 * 10 ^ P) (divAdjP A B).2.1 (e1 - e2 - ((divAdjP A B).2.2 + P)) =
      divQ P m s (A * 10 ^ divScale P A B) B (e1 - e2 - divScale P A B) := by
    rw [← divQ_common P m s (A * 10 ^ divScale P A B) B _ k2, ha, hb, hadj]
    have l : A * 10 ^ divScale P A B * 10 ^ k2 = A * 10 ^ (divScale P A B + k2) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
    have c : A * 10 ^ k1 * 10 ^ P = A * 10 ^ (k1 + P) := by rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [l, c]
    have q2 : A * 10 ^ (divScale P A B + k2) / (B * 10 ^ k2) = A * 10 ^ divScale P A B / B := by
      rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ pk2]
    have q1 : A * 10 ^ (k1 + P) / (B * 10 ^ k2) = (divAdjP A B).1 * 10 ^ P / (divAdjP A B).2.1 := by
      rw [ha, hb, Nat.mul_assoc, ← Nat.pow_add]
    have e1' : e1 - e2 - ((k1 : Int) - k2 + P) = (e1 - e2 + k2) - ((k1 + P : Nat) : Int) := by push_cast; omega
    have e2' : e1 - e2 - (divScale P A B : Int) = (e1 - e2 + k2) - ((divScale P A B + k2 : Nat) : Int) := by
      push_cast; omega
    have big' := ndig_mono big
    rw [ndig_eq (10 ^ (P + 1)) (P + 2) (one_le_pow10 _) (by simp) (Nat.pow_lt_pow_right (by omega) (by omega))]
      at big'
    rw [e1', e2']
    apply divQ_any P m s A (B * 10 ^ k2) _ (Nat.mul_pos hB pk2)
    · rw [q1]; exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, ndig_zero] at nd; omega)
    · rw [q1, nd]; omega
    · rw [q2]; exact Nat.le_trans (one_le_pow10 _) big
    · rw [q2]; omega
  rw [← canon]
  unfold divCode
  generalize (divAdjP A B).1 = a at *
  generalize (divAdjP A B).2.1 = b at *
  generalize (divAdjP A B).2.2 = adj at *
  have hN : P < ndig (a * 10 ^ P / b) := by omega
  have rlt := Nat.mod_lt (a * 10 ^ P) bpos
  have dq : divQ P m s (a * 10 ^ P) b (e1 - e2 - (adj + P)) =
      rndC P m s (a * 10 ^ P / b) (e1 - e2 - (adj + P)) (decide (a * 10 ^ P % b ≠ 0)) := by
    unfold divQ; rw [rndC_divF P m s _ _ b _ rlt hN]
  rw [dq]
  have lt := (rndC_digits P m s _ (e1 - e2 - (adj + P)) (decide (a * 10 ^ P % b ≠ 0)) hP hN)
  have ltP : (rndC P m s (a * 10 ^ P / b) (e1 - e2 - (adj + P)) (decide (a * 10 ^ P % b ≠ 0))).2.1 < 10 ^ P := by
    have := ndig_lt (rndC P m s (a * 10 ^ P / b) (e1 - e2 - (adj + P)) (decide (a * 10 ^ P % b ≠ 0))).2.1
    rw [lt.2.2.1] at this; exact this
  by_cases br : a * 10 ^ P % b ≠ 0 ∨ adj + P < 0
  · rw [ite_t br]; exact sameAs_self P _ ltP
  · rw [ite_f br]
    have r0 : a * 10 ^ P % b = 0 := by omega
    rw [r0] at ltP ⊢
    simp only [ne_eq, not_true_eq_false, decide_false] at ltP ⊢
    have nn : 0 ≤ adj + P := by omega
    generalize hN' : a * 10 ^ P / b = N at *
    have Npos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by rw [h0, ndig_zero] at nd; omega)
    obtain ⟨z, hz, hze, -, spos⟩ := strip_spec N 0 Npos
    unfold stripKP
    generalize (strip N 0).1 = st at *
    generalize (strip N 0).2 = zz at *
    subst hze
    obtain ⟨k, hk⟩ : ∃ k : Nat, min ((0 : Int) + z) (adj + P) = k := ⟨(min ((0 : Int) + z) (adj + P)).toNat, by omega⟩
    have kz : k ≤ z := by omega
    rw [hk, show (((0 : Int) + z) - k).toNat = z - k by omega]
    have nst : ndig N = ndig st + z := by rw [hz]; exact ndig_mul st z spos
    by_cases k0 : k = 0
    · subst k0
      rw [Nat.sub_zero, ← hz, Int.natCast_zero, Int.add_zero]
      have : rndCtx P m s N (e1 - e2 - (adj + P)) false = rndC P m s N (e1 - e2 - (adj + P)) false := by
        unfold rndCtx; rw [ite_t hN]
      rw [this]; exact sameAs_self P _ ltP
    · have z1 : 1 ≤ z := by omega
      have nc : ndig (st * 10 ^ (z - k)) = P + 1 - k := by rw [ndig_mul st _ spos]; omega
      have rc : rndCtx P m s (st * 10 ^ (z - k)) (e1 - e2 - (adj + P) + k) false =
          (s, st * 10 ^ (z - k), e1 - e2 - (adj + P) + k) := by
        unfold rndCtx; rw [ite_f (by omega)]
      have N10 : N / 10 = st * 10 ^ (z - 1) := by
        rw [hz, show z = (z - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
        simp
      have Nm : N % 10 = 0 := by
        rw [hz, show z = (z - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]; simp
      have nlt : N < 10 ^ (P + 1) := by have := ndig_lt N; rwa [nd] at this
      have lc : rndC P m s N (e1 - e2 - (adj + P)) false = (s, N / 10, e1 - e2 - (adj + P) + 1) := by
        unfold rndC qC
        rw [show ndig N - P = 1 by omega]
        have g0 : N % 10 ^ 1 / 10 ^ (1 - 1) = 0 := by simp [Nm]
        have inc : incC m s (N / 10 ^ 1) (N % 10 ^ 1 / 10 ^ (1 - 1)) (false || decide (N % 10 ^ (1 - 1) ≠ 0)) =
            false := by
          rw [g0]; cases m <;> simp [incC, Nat.mod_one]
        rw [inc]
        have ne : N / 10 ^ 1 + 0 ≠ 10 ^ P := by
          rw [Nat.pow_succ] at nlt; simp; omega
        simp only [ite_false, Bool.false_eq_true] 
        rw [ite_f ne]
        simp
      rw [rc, lc]
      have nd10 : ndig (N / 10) = P := by rw [N10, ndig_mul st _ spos]; omega
      refine ⟨rfl, ?_, ?_, ?_⟩
      · have := ndig_lt (st * 10 ^ (z - k)); rw [nc] at this
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      · simp only [nc, nd10]; omega
      · simp only
        rw [show min (e1 - e2 - (adj + ↑P) + ↑k) (e1 - e2 - (adj + ↑P) + 1) = e1 - e2 - (adj + ↑P) + 1 by omega,
          show (e1 - e2 - (adj + ↑P) + ↑k - (e1 - e2 - (adj + ↑P) + 1)).toNat = k - 1 by omega,
          show (e1 - e2 - (adj + ↑P) + 1 - (e1 - e2 - (adj + ↑P) + 1)).toNat = 0 by omega, N10,
          Nat.mul_assoc, ← Nat.pow_add, show z - k + (k - 1) = z - 1 by omega]
        simp

end DecimalLaws
