module

public import Lynx
public import DecimalLaws.Digits
public import DecimalLaws.AnyCtx

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
Rounding to `P` digits with a rounding mode as arithmetic on naturals. `rndL`
rounds from the whole dropped part, as the laws state it; `rndC` rounds from
the first dropped digit and whether anything after it, or a sticky bit, is
nonzero, as `precision/5` does. They agree whenever the sticky bit says
whether some digits appended below the coefficient are nonzero (`rndC_tail`).
-/

namespace DecimalLaws

/-- The increment decision of the laws from the dropped part `rest` of the
`unit` that the kept digits count. -/
def incL (m : Mode) (s : Int) (kept rest unit : Nat) : Bool :=
  match m with
  | .down => false
  | .up => decide (0 < rest)
  | .ceiling => decide (0 < rest) && decide (s = 1)
  | .floor => decide (0 < rest) && decide (s = -1)
  | .half_up => decide (unit ≤ 2 * rest)
  | .half_down => decide (unit < 2 * rest)
  | .half_even => decide (unit < 2 * rest) || (decide (2 * rest = unit) && decide (kept % 2 = 1))

/-- The increment decision of `increment?/5` from the guard digit `g` and
whether anything after it is nonzero. -/
def incC (m : Mode) (s : Int) (kept g : Nat) (rest : Bool) : Bool :=
  match m with
  | .down => false
  | .up => decide (g ≠ 0) || rest
  | .ceiling => decide (s = 1) && (decide (g ≠ 0) || rest)
  | .floor => decide (s = -1) && (decide (g ≠ 0) || rest)
  | .half_up => decide (5 ≤ g)
  | .half_even => if g = 5 then rest || decide (kept % 2 = 1) else decide (5 < g)
  | .half_down => decide (5 < g) || (decide (g = 5) && rest)

theorem incC_eq (m : Mode) (s : Int) (kept g r U : Nat) (hg : g < 10) (hr : r < U) :
    incC m s kept g (decide (r ≠ 0)) = incL m s kept (g * U + r) (10 * U) := by
  have g10 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 := by omega
  rcases g10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases m <;> simp only [incC, incL, ↓reduceIte] <;> rw [Bool.eq_iff_iff] <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.reduceEqDiff, ↓reduceIte, true_and,
      ne_eq, not_true, not_false_eq_true, true_or, false_or, or_false, false_and, and_false, or_true, and_true,
      Nat.lt_irrefl, true_iff, iff_true] <;>
    omega

theorem pow10_posA (k : Nat) : 0 < 10 ^ k := Nat.pos_of_ne_zero (by simp)

/-- `c` at exponent `e` rounded to `P` digits with mode `m`, a carry to
`10 ^ P` kept at `P` digits one exponent up: `rounded_to/3`. -/
def rndL (P : Nat) (m : Mode) (s : Int) (c : Nat) (e : Int) : Int × Nat × Int :=
  if P < ndig c then
    if c / 10 ^ (ndig c - P) + (if incL m s (c / 10 ^ (ndig c - P)) (c % 10 ^ (ndig c - P)) (10 ^ (ndig c - P))
        then 1 else 0) = 10 ^ P then
      (s, (c / 10 ^ (ndig c - P) + (if incL m s (c / 10 ^ (ndig c - P)) (c % 10 ^ (ndig c - P))
        (10 ^ (ndig c - P)) then 1 else 0)) / 10, e + (ndig c - P : Nat) + 1)
    else
      (s, c / 10 ^ (ndig c - P) + (if incL m s (c / 10 ^ (ndig c - P)) (c % 10 ^ (ndig c - P))
        (10 ^ (ndig c - P)) then 1 else 0), e + (ndig c - P : Nat))
  else (s, c, e)

/-- The coefficient `precision/5` rounds `c` to with `d` digits dropped. -/
def qC (m : Mode) (s : Int) (c d : Nat) (st : Bool) : Nat :=
  c / 10 ^ d + if incC m s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1)) (st || decide (c % 10 ^ (d - 1) ≠ 0))
    then 1 else 0

/-- `c` at exponent `e` with the sticky bit `st` rounded to `P < ndig c` digits
as `do_precision/7` does. -/
def rndC (P : Nat) (m : Mode) (s : Int) (c : Nat) (e : Int) (st : Bool) : Int × Nat × Int :=
  if qC m s c (ndig c - P) st = 10 ^ P then (s, qC m s c (ndig c - P) st / 10, e + (ndig c - P : Nat) + 1)
  else (s, qC m s c (ndig c - P) st, e + (ndig c - P : Nat))

theorem ndig_tailA (A m t : Nat) (A1 : 1 ≤ A) (ht : t < 10 ^ m) : ndig (A * 10 ^ m + t) = ndig A + m := by
  have lo := ndig_le A A1
  have hi := ndig_lt A
  have one := ndig_pos A
  have pm := pow10_posA m
  apply ndig_eq
  · exact Nat.le_trans (Nat.le_trans A1 (Nat.le_mul_of_pos_right _ pm)) (Nat.le_add_right _ _)
  · have : ndig A + m - 1 = (ndig A - 1) + m := by omega
    rw [this, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lo) (Nat.le_add_right _ _)
  · rw [Nat.pow_add]
    have : (A + 1) * 10 ^ m ≤ 10 ^ ndig A * 10 ^ m := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem ndig_zero : ndig 0 = 1 := by rw [ndig]; simp

theorem one_le_of_ndig {c P : Nat} (hP : 1 ≤ P) (h : P < ndig c) : 1 ≤ c := by
  apply Classical.byContradiction; intro h0
  have : c = 0 := by omega
  subst this; rw [ndig_zero] at h; omega

/-- Rounding the coefficient `A` with a sticky bit for the digits `t` appended
below it is rounding `A * 10 ^ k + t`. -/
theorem rndC_tail (P : Nat) (m : Mode) (s : Int) (A : Nat) (e : Int) (k t : Nat) (hP : 1 ≤ P)
    (hA : P < ndig A) (ht : t < 10 ^ k) :
    rndC P m s A e (decide (t ≠ 0)) = rndL P m s (A * 10 ^ k + t) (e - k) := by
  have A1 := one_le_of_ndig hP hA
  have nX := ndig_tailA A k t A1 ht
  obtain ⟨d, hd⟩ : ∃ d, ndig A - P = d + 1 := ⟨ndig A - P - 1, by omega⟩
  have hd' : ndig (A * 10 ^ k + t) - P = (d + 1) + k := by omega
  have pk := pow10_posA k
  have pd := pow10_posA d
  have q : (A * 10 ^ k + t) / 10 ^ k = A := by
    rw [Nat.mul_comm, Nat.mul_add_div pk, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hmul : 10 ^ ((d + 1) + k) = 10 ^ k * 10 ^ (d + 1) := by rw [Nat.pow_add, Nat.mul_comm]
  have hdiv : (A * 10 ^ k + t) / 10 ^ ((d + 1) + k) = A / 10 ^ (d + 1) := by
    rw [hmul, ← Nat.div_div_eq_div_mul, q]
  have hmod : (A * 10 ^ k + t) % 10 ^ ((d + 1) + k) = t + 10 ^ k * (A % 10 ^ (d + 1)) := by
    rw [hmul, Nat.mod_mul, q]
    congr 1
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have split : A % 10 ^ (d + 1) = A % 10 ^ (d + 1) / 10 ^ d * 10 ^ d + A % 10 ^ d := by
    have := Nat.div_add_mod (A % 10 ^ (d + 1)) (10 ^ d)
    rw [Nat.pow_succ, Nat.mod_mul_right_mod] at this
    rw [Nat.pow_succ]
    rw [Nat.mul_comm] at this
    omega
  have g10 : A % 10 ^ (d + 1) / 10 ^ d < 10 := by
    rw [Nat.div_lt_iff_lt_mul pd, ← Nat.pow_succ']; exact Nat.mod_lt _ (pow10_posA _)
  have r_lt : A % 10 ^ d * 10 ^ k + t < 10 ^ d * 10 ^ k := by
    have := Nat.mod_lt A pd
    have : (A % 10 ^ d + 1) * 10 ^ k ≤ 10 ^ d * 10 ^ k := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have rem_eq : t + 10 ^ k * (A % 10 ^ (d + 1)) =
      A % 10 ^ (d + 1) / 10 ^ d * (10 ^ d * 10 ^ k) + (A % 10 ^ d * 10 ^ k + t) := by
    conv => lhs; rw [split]
    rw [Nat.mul_add, Nat.mul_comm (10 ^ k) (_ * 10 ^ d), Nat.mul_comm (10 ^ k) (A % 10 ^ d), Nat.mul_assoc]
    omega
  have unit_eq : 10 ^ ((d + 1) + k) = 10 * (10 ^ d * 10 ^ k) := by
    rw [Nat.pow_add, Nat.pow_succ]; rw [Nat.mul_comm (10 ^ d) 10, Nat.mul_assoc]
  have rz : (decide (t ≠ 0) || decide (A % 10 ^ d ≠ 0)) = decide (A % 10 ^ d * 10 ^ k + t ≠ 0) := by
    by_cases h1 : t = 0 <;> by_cases h2 : A % 10 ^ d = 0 <;> simp [h1, h2]
    · exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.pos_of_ne_zero h2) pk)
  have inc := incC_eq m s (A / 10 ^ (d + 1)) (A % 10 ^ (d + 1) / 10 ^ d) _ _ g10 r_lt
  unfold rndC rndL qC
  rw [ite_t (show P < ndig (A * 10 ^ k + t) by omega), hd', hd, hdiv, hmod, Nat.add_sub_cancel, rz, inc,
    rem_eq, unit_eq]
  have ex : e - (k : Int) + (((d + 1) + k : Nat) : Int) = e + ((d + 1 : Nat) : Int) := by push_cast; omega
  rw [ex]

theorem rndC_eq (P : Nat) (m : Mode) (s : Int) (c : Nat) (e : Int) (hP : 1 ≤ P) (hc : P < ndig c) :
    rndC P m s c e false = rndL P m s c e := by
  have := rndC_tail P m s c e 0 0 hP hc (by simp)
  simpa using this

/-- The coefficient rounded to `P` digits has `P` digits. -/
theorem qC_range (P : Nat) (m : Mode) (s : Int) (c : Nat) (st : Bool) (hP : 1 ≤ P) (hc : P < ndig c) :
    10 ^ (P - 1) ≤ qC m s c (ndig c - P) st ∧ qC m s c (ndig c - P) st ≤ 10 ^ P := by
  have c1 := one_le_of_ndig hP hc
  have lo := ndig_le c c1
  have hi := ndig_lt c
  have pd := pow10_posA (ndig c - P)
  have e1 : 10 ^ (ndig c - 1) = 10 ^ (P - 1) * 10 ^ (ndig c - P) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e2 : 10 ^ ndig c = 10 ^ P * 10 ^ (ndig c - P) := by
    rw [← Nat.pow_add]; congr 1; omega
  have a : 10 ^ (P - 1) ≤ c / 10 ^ (ndig c - P) := by
    rw [Nat.le_div_iff_mul_le pd, ← e1]; exact lo
  have b : c / 10 ^ (ndig c - P) < 10 ^ P := by
    rw [Nat.div_lt_iff_lt_mul pd, ← e2]; exact hi
  unfold qC
  constructor
  · exact Nat.le_trans a (Nat.le_add_right _ _)
  · split <;> omega

theorem pow_pred_mul (P : Nat) (hP : 1 ≤ P) : 10 ^ P = 10 ^ (P - 1) * 10 := by
  rw [← Nat.pow_succ]; congr 1; omega

/-- The rounded coefficient has `P` digits and is not zero. -/
theorem rndC_digits (P : Nat) (m : Mode) (s : Int) (c : Nat) (e : Int) (st : Bool) (hP : 1 ≤ P)
    (hc : P < ndig c) :
    (rndC P m s c e st).1 = s ∧ (rndC P m s c e st).2.1 ≠ 0 ∧ ndig (rndC P m s c e st).2.1 = P ∧
      ((rndC P m s c e st).2.2 = e + (ndig c - P : Nat) ∨
        (qC m s c (ndig c - P) st = 10 ^ P ∧ (rndC P m s c e st).2.1 = 10 ^ (P - 1) ∧
          (rndC P m s c e st).2.2 = e + (ndig c - P : Nat) + 1)) := by
  obtain ⟨lo, hi⟩ := qC_range P m s c st hP hc
  have pp := pow10_posA (P - 1)
  have e10 := pow_pred_mul P hP
  have d10 : 10 ^ P / 10 = 10 ^ (P - 1) := by rw [e10, Nat.mul_div_cancel _ (by omega)]
  unfold rndC
  generalize qC m s c (ndig c - P) st = q at lo hi ⊢
  by_cases top : q = 10 ^ P
  · subst top
    simp only [ite_true, d10]
    refine ⟨by simp, by omega, ?_, Or.inr ⟨by simp, by simp, by simp⟩⟩
    apply ndig_eq _ _ pp (Nat.le_refl _)
    rw [e10]; omega
  · simp only [top, ite_false]
    exact ⟨by simp, by omega, ndig_eq _ _ (by omega) lo (by omega), Or.inl (by simp)⟩

end DecimalLaws
