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
The General Decimal Arithmetic result of an exact decimal in the default
context as arithmetic, as the laws' `fit/1` states it: a zero has its exponent
held between etiny and emax, a value whose adjusted exponent is below emin is
rounded half up at etiny (`rq`), and any other value is rounded to 34 digits
(`rndL`) and overflows to Infinity above emax (`fitV`, with the flags `fitF`).
Rounding off digits half up only reads the digits below the first dropped one
through whether they are nonzero (`rq_tail`).
-/

namespace DecimalLaws

/-- The coefficient `c` with its last `d` digits rounded off half up. -/
def rq (c d : Nat) : Nat := c / 10 ^ d + if 10 ^ d ≤ 2 * (c % 10 ^ d) then 1 else 0

/-- The guard digit decides half up rounding the same as the dropped part. -/
theorem guard_iff (c d : Nat) (hd : 1 ≤ d) :
    5 ≤ c % 10 ^ d / 10 ^ (d - 1) ↔ 10 ^ d ≤ 2 * (c % 10 ^ d) := by
  have p := pow10_posA (d - 1)
  have e : 10 ^ d = 10 ^ (d - 1) * 10 := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [Nat.le_div_iff_mul_le p, e]
  omega

theorem half_tail (a t P M : Nat) (hP : P % 2 = 0) (ht : t < M) :
    P * M ≤ 2 * (t + M * a) ↔ P ≤ 2 * a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have h2 : 2 * a + 2 ≤ P := by omega
    have h3 : (2 * a + 2) * M ≤ P * M := Nat.mul_le_mul_right _ h2
    have h4 : (2 * a + 2) * M = 2 * (M * a) + 2 * M := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm a M]
    omega
  · intro h
    have h3 : P * M ≤ 2 * a * M := Nat.mul_le_mul_right _ h
    have h4 : 2 * a * M = 2 * (M * a) := by rw [Nat.mul_assoc, Nat.mul_comm a M]
    omega

/-- Rounding off `d + m` digits of `A` followed by the digits `t` is rounding
off `d` digits of `A`. -/
theorem rq_tail (A m t d : Nat) (hd : 1 ≤ d) (ht : t < 10 ^ m) : rq (A * 10 ^ m + t) (d + m) = rq A d := by
  have pm := pow10_posA m
  have pd := pow10_posA d
  have q : (A * 10 ^ m + t) / 10 ^ m = A := by
    rw [Nat.mul_comm, Nat.mul_add_div pm, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hmul : 10 ^ (d + m) = 10 ^ m * 10 ^ d := by rw [Nat.pow_add, Nat.mul_comm]
  have hdiv : (A * 10 ^ m + t) / 10 ^ (d + m) = A / 10 ^ d := by
    rw [hmul, ← Nat.div_div_eq_div_mul, q]
  have hmod : (A * 10 ^ m + t) % 10 ^ (d + m) = t + 10 ^ m * (A % 10 ^ d) := by
    rw [hmul, Nat.mod_mul, q]
    congr 1
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have even : 10 ^ d % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.pow_succ]; omega
  have ht' := half_tail (A % 10 ^ d) t (10 ^ d) (10 ^ m) even ht
  unfold rq
  rw [hdiv, hmod, Nat.pow_add]
  simp only [ht']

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

/-- The operand and sticky bit `r` passed to the context stand for the exact
decimal with sign `s`, coefficient `X` and exponent `e`: `X` is the operand's
coefficient followed by some digits `t`, more than 34 digits in all when there
are any, and the sticky bit says whether `t` is nonzero. -/
def Stands (r : Int × Nat × Int × Bool) (s : Int) (X : Nat) (e : Int) : Prop :=
  r.1 = s ∧ ∃ k t : Nat, t < 10 ^ k ∧ X = r.2.1 * 10 ^ k + t ∧ e = r.2.2.1 - k ∧
    r.2.2.2 = decide (t ≠ 0) ∧ ((k ≠ 0 ∨ t ≠ 0) → 34 < ndig r.2.1)

theorem stands_exact (s : Int) (c : Nat) (e : Int) : Stands (s, c, e, false) s c e :=
  ⟨rfl, 0, 0, by simp, by simp, by simp, by simp, by simp⟩

end DecimalLaws
