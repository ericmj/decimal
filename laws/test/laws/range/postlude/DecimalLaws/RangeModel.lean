module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.Digits
public import DecimalLaws.AnyCode

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The General Decimal Arithmetic result of an exact decimal in a context with
precision `P`, rounding mode `m` and exponent limits `emax` and `emin`, as the
laws' `fit_in/2` states it: a zero has its exponent held between etiny and
emax, a value whose adjusted exponent is below emin is rounded at etiny
(`qL`), and any other value is rounded to `P` digits (`rndL`) and overflows
above emax (`fitVA`, with the flags `fitFA`). The default context's `fit/1`
(`fitV`, `fitF`, rounding half up at etiny with `rq`) is its instance at
precision 34, half up, emax 6144 and emin -6143 (`fitV_eq`, `fitF_eq`).
Rounding at etiny from an operand that stands for the exact decimal, as
`subnormal/3` does (`qS`), is rounding the exact decimal (`qS_tail`).
-/

namespace DecimalLaws

/-- The coefficient `c` with its last `d` digits rounded off half up. -/
def rq (c d : Nat) : Nat := c / 10 ^ d + if 10 ^ d ≤ 2 * (c % 10 ^ d) then 1 else 0

/-- `%Decimal{sign: s, coef: :inf}`, in the field order of the translated struct
literals. -/
abbrev infT (s : Int) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "exp", .integer 0), (.atom "sign", .integer s),
    (.atom "coef", .atom "inf")]

/-- The digits rounding at etiny drops from a value at exponent `e`. -/
def tinyDrop (e : Int) : Nat := (-6176 - e).toNat

/-- `X` at exponent `e` rounded to 34 digits half up, as `rounded/1` does. -/
abbrev rndF (s : Int) (X : Nat) (e : Int) : Int × Nat × Int := rndL 34 .half_up s X e

/-- The rounded value's adjusted exponent is above emax. -/
def overF (s : Int) (X : Nat) (e : Int) : Prop := 6144 < (rndF s X e).2.2 + ndig (rndF s X e).2.1 - 1

instance (s : Int) (X : Nat) (e : Int) : Decidable (overF s X e) := by unfold overF; infer_instance

/-- The result `fit/1` gives for the exact decimal with sign `s`, coefficient
`X` and exponent `e`. -/
def fitV (s : Int) (X : Nat) (e : Int) : Term :=
  if X = 0 then dec s 0 (if 6144 < e then 6144 else if e < -6176 then -6176 else e)
  else if e + ndig X - 1 < -6143 then dec s (rq X (tinyDrop e)) (e + tinyDrop e)
  else if overF s X e then infT s
  else decA (rndF s X e)

/-- The sorted flags `fit/1` gives for the exact decimal with sign `s`,
coefficient `X` and exponent `e`. -/
def fitF (s : Int) (X : Nat) (e : Int) : List String :=
  if X = 0 then (if 6144 < e ∨ e < -6176 then ["clamped"] else [])
  else if e + ndig X - 1 < -6143 then
    (if rq X (tinyDrop e) = 0 then ["clamped", "inexact", "rounded", "subnormal", "underflow"]
      else if X % 10 ^ tinyDrop e ≠ 0 then ["inexact", "rounded", "subnormal", "underflow"]
      else if 0 < tinyDrop e then ["rounded", "subnormal"]
      else ["subnormal"])
  else if overF s X e then ["inexact", "overflow", "rounded"]
  else if X % 10 ^ (ndig X - 34) ≠ 0 then ["inexact", "rounded"]
  else if 34 < ndig X then ["rounded"]
  else []

/-- The operand and sticky bit `r` passed to a context of precision `P` stand
for the exact decimal with sign `s`, coefficient `X` and exponent `e`: `X` is
the operand's coefficient followed by some digits `t`, the coefficient having
more than `P` digits when there are any, and the sticky bit says whether `t` is
nonzero. -/
def Stands (P : Nat) (r : Int × Nat × Int × Bool) (s : Int) (X : Nat) (e : Int) : Prop :=
  r.1 = s ∧ ∃ k t : Nat, t < 10 ^ k ∧ X = r.2.1 * 10 ^ k + t ∧ e = r.2.2.1 - k ∧
    r.2.2.2 = decide (t ≠ 0) ∧ ((k ≠ 0 ∨ t ≠ 0) → P < ndig r.2.1)

theorem stands_exact (P : Nat) (s : Int) (c : Nat) (e : Int) : Stands P (s, c, e, false) s c e :=
  ⟨rfl, 0, 0, by simp, by simp, by simp, by simp, by simp⟩

/-- The coefficient `c` with its last `d` digits rounded off with mode `m` for
the sign `s`, as `round_off_in/4` does. -/
def qL (m : Mode) (s : Int) (c d : Nat) : Nat :=
  c / 10 ^ d + if incL m s (c / 10 ^ d) (c % 10 ^ d) (10 ^ d) then 1 else 0

/-- Whether a value of sign `s` overflows to Infinity under mode `m`, as
`overflow_to_infinity?/2` decides. -/
def ovInf (m : Mode) (s : Int) : Bool :=
  match m with
  | .down => false
  | .floor => decide (s = -1)
  | .ceiling => decide (s = 1)
  | _ => true

/-- The result of an overflow: Infinity, or the largest finite value. -/
def ovV (P : Nat) (m : Mode) (emax s : Int) : Term :=
  if ovInf m s then infT s else dec s ((10 : Int) ^ P - 1) (emax - P + 1)

/-- The digits rounding at etiny drops from a value at exponent `e`. -/
def tdA (P : Nat) (emin e : Int) : Nat := (emin - P + 1 - e).toNat

/-- The adjusted exponent of `X` at exponent `e` rounded to `P` digits. -/
def adjL (P : Nat) (m : Mode) (s : Int) (X : Nat) (e : Int) : Int :=
  (rndL P m s X e).2.2 + ndig (rndL P m s X e).2.1 - 1

/-- The result `fit_in/2` gives for the exact decimal with sign `s`,
coefficient `X` and exponent `e`. -/
def fitVA (P : Nat) (m : Mode) (emax emin s : Int) (X : Nat) (e : Int) : Term :=
  if X = 0 then dec s 0 (if emax < e then emax else if e < emin - P + 1 then emin - P + 1 else e)
  else if e + ndig X - 1 < emin then dec s (qL m s X (tdA P emin e)) (e + tdA P emin e)
  else if emax < adjL P m s X e then ovV P m emax s
  else decA (rndL P m s X e)

/-- The sorted flags `fit_in/2` gives for the exact decimal with sign `s`,
coefficient `X` and exponent `e`. -/
def fitFA (P : Nat) (m : Mode) (emax emin s : Int) (X : Nat) (e : Int) : List String :=
  if X = 0 then (if emax < e ∨ e < emin - P + 1 then ["clamped"] else [])
  else if e + ndig X - 1 < emin then
    (if qL m s X (tdA P emin e) = 0 then ["clamped", "inexact", "rounded", "subnormal", "underflow"]
      else if X % 10 ^ tdA P emin e ≠ 0 then ["inexact", "rounded", "subnormal", "underflow"]
      else if 0 < tdA P emin e then ["rounded", "subnormal"]
      else ["subnormal"])
  else if emax < adjL P m s X e then ["inexact", "overflow", "rounded"]
  else if X % 10 ^ (ndig X - P) ≠ 0 then ["inexact", "rounded"]
  else if P < ndig X then ["rounded"]
  else []

/-- Nothing dropped is never rounded up. -/
theorem incL_zero (m : Mode) (s : Int) (kept unit : Nat) (hu : 1 ≤ unit) : incL m s kept 0 unit = false := by
  cases m <;> simp [incL] <;> omega

theorem qL_zero (m : Mode) (s : Int) (c : Nat) : qL m s c 0 = c := by
  unfold qL
  rw [Nat.pow_zero, Nat.mod_one, incL_zero _ _ _ _ (by omega)]
  simp

theorem incC_zero (m : Mode) (s : Int) (kept : Nat) : incC m s kept 0 false = false := by
  cases m <;> simp [incC]

theorem qS_zero (m : Mode) (s : Int) (c : Nat) : qS m s c 0 false = c := by
  unfold qS
  simp [Nat.mod_one, incC_zero]

/-- Rounding at etiny from the coefficient `c` with a sticky bit for the
digits `t` appended below it is rounding `c * 10 ^ k + t`. -/
theorem qS_tail (m : Mode) (s : Int) (c d k t : Nat) (hd : 1 ≤ d) (ht : t < 10 ^ k) :
    qS m s c d (decide (t ≠ 0)) = qL m s (c * 10 ^ k + t) (d + k) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have pk := pow10_posA k
  have pd := pow10_posA d'
  have q : (c * 10 ^ k + t) / 10 ^ k = c := by
    rw [Nat.mul_comm, Nat.mul_add_div pk, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hmul : 10 ^ ((d' + 1) + k) = 10 ^ k * 10 ^ (d' + 1) := by rw [Nat.pow_add, Nat.mul_comm]
  have hdiv : (c * 10 ^ k + t) / 10 ^ ((d' + 1) + k) = c / 10 ^ (d' + 1) := by
    rw [hmul, ← Nat.div_div_eq_div_mul, q]
  have hmod : (c * 10 ^ k + t) % 10 ^ ((d' + 1) + k) = t + 10 ^ k * (c % 10 ^ (d' + 1)) := by
    rw [hmul, Nat.mod_mul, q]
    congr 1
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have split : c % 10 ^ (d' + 1) = c % 10 ^ (d' + 1) / 10 ^ d' * 10 ^ d' + c % 10 ^ d' := by
    have := Nat.div_add_mod (c % 10 ^ (d' + 1)) (10 ^ d')
    rw [Nat.pow_succ, Nat.mod_mul_right_mod] at this
    rw [Nat.pow_succ]
    rw [Nat.mul_comm] at this
    omega
  have g10 : c % 10 ^ (d' + 1) / 10 ^ d' < 10 := by
    rw [Nat.div_lt_iff_lt_mul pd, ← Nat.pow_succ']; exact Nat.mod_lt _ (pow10_posA _)
  have r_lt : c % 10 ^ d' * 10 ^ k + t < 10 ^ d' * 10 ^ k := by
    have := Nat.mod_lt c pd
    have : (c % 10 ^ d' + 1) * 10 ^ k ≤ 10 ^ d' * 10 ^ k := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have rem_eq : t + 10 ^ k * (c % 10 ^ (d' + 1)) =
      c % 10 ^ (d' + 1) / 10 ^ d' * (10 ^ d' * 10 ^ k) + (c % 10 ^ d' * 10 ^ k + t) := by
    conv => lhs; rw [split]
    rw [Nat.mul_add, Nat.mul_comm (10 ^ k) (_ * 10 ^ d'), Nat.mul_comm (10 ^ k) (c % 10 ^ d'), Nat.mul_assoc]
    omega
  have unit_eq : 10 ^ ((d' + 1) + k) = 10 * (10 ^ d' * 10 ^ k) := by
    rw [Nat.pow_add, Nat.pow_succ]; rw [Nat.mul_comm (10 ^ d') 10, Nat.mul_assoc]
  have rz : (decide (t ≠ 0) || decide (c % 10 ^ d' ≠ 0)) = decide (c % 10 ^ d' * 10 ^ k + t ≠ 0) := by
    by_cases h1 : t = 0 <;> by_cases h2 : c % 10 ^ d' = 0 <;> simp [h1, h2]
    · exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.pos_of_ne_zero h2) pk)
  have inc := incC_eq m s (c / 10 ^ (d' + 1)) (c % 10 ^ (d' + 1) / 10 ^ d') _ _ g10 r_lt
  unfold qS qL
  rw [hdiv, hmod, Nat.add_sub_cancel, rz, inc, rem_eq, unit_eq]

theorem rq_qL (s : Int) (c d : Nat) : rq c d = qL .half_up s c d := by
  unfold rq qL incL; simp

theorem fitV_eq (s : Int) (X : Nat) (e : Int) : fitV s X e = fitVA 34 .half_up 6144 (-6143) s X e := by
  have td : tinyDrop e = tdA 34 (-6143) e := by unfold tinyDrop tdA; omega
  have ov : overF s X e ↔ 6144 < adjL 34 .half_up s X e := Iff.rfl
  unfold fitV fitVA
  simp only [ov, td, ← rq_qL, ovV, ovInf, ite_true]
  simp only [show (-6143 : Int) - ((34 : Nat) : Int) + 1 = -6176 by omega]

theorem fitF_eq (s : Int) (X : Nat) (e : Int) : fitF s X e = fitFA 34 .half_up 6144 (-6143) s X e := by
  have td : tinyDrop e = tdA 34 (-6143) e := by unfold tinyDrop tdA; omega
  have ov : overF s X e ↔ 6144 < adjL 34 .half_up s X e := Iff.rfl
  unfold fitF fitFA
  simp only [ov, td, ← rq_qL]
  simp only [show (-6143 : Int) - ((34 : Nat) : Int) + 1 = -6176 by omega]

end DecimalLaws
