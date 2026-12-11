module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import DecimalLaws.Common

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)

/-!
The terms and guards the conversion code evaluates, as the compare group states
them, and the property `Mid` that `nearest?/2` checks: a normal float `v` with
a decimal magnitude `X` between the midpoints to its neighbours, ties going to
an even significand.
-/

namespace DecimalLaws

/-- The boolean atom of a decidable proposition. -/
def tb (p : Prop) [Decidable p] : Term := if p then .atom "true" else .atom "false"

theorem tb_of_pos {p : Prop} [Decidable p] (h : p) : tb p = .atom "true" := by simp [tb, h]
theorem tb_of_neg {p : Prop} [Decidable p] (h : ¬p) : tb p = .atom "false" := by simp [tb, h]
theorem tb_true : tb True = .atom "true" := by simp [tb]
theorem tb_false : tb False = .atom "false" := by simp [tb]

theorem lt_int (a b : Int) : Erlang.erlang.«</2» (.integer a) (.integer b) = .ok (tb (a < b)) := by
  by_cases h : a < b <;> simp [Erlang.erlang.«</2», tb, h, Int.compare_eq_ite_lt] <;> split <;>
    simp_all <;> omega

theorem gt_int (a b : Int) : Erlang.erlang.«>/2» (.integer a) (.integer b) = .ok (tb (b < a)) := by
  by_cases h : b < a <;> simp [Erlang.erlang.«>/2», tb, h, Int.compare_eq_ite_lt] <;> (repeat' split) <;>
    (try simp_all) <;> omega

theorem ge_int (a b : Int) : Erlang.erlang.«>=/2» (.integer a) (.integer b) = .ok (tb (b ≤ a)) := by
  by_cases h : b ≤ a <;> simp [Erlang.erlang.«>=/2», tb, h, Int.compare_eq_ite_lt] <;> (repeat' split) <;>
    simp_all <;> omega

theorem le_int (a b : Int) : Erlang.erlang.«=</2» (.integer a) (.integer b) = .ok (tb (a ≤ b)) := by
  by_cases h : a ≤ b <;> simp [Erlang.erlang.«=</2», tb, h, Int.compare_eq_ite_lt] <;> (repeat' split) <;>
    simp_all <;> omega

theorem eq_int (a b : Int) : Erlang.erlang.«==/2» (.integer a) (.integer b) = .ok (tb (a = b)) := by
  by_cases h : a = b <;> simp [Erlang.erlang.«==/2», tb, h]

theorem eqx_int (a b : Int) : Erlang.erlang.«=:=/2» (.integer a) (.integer b) = .ok (tb (a = b)) := by
  by_cases h : a = b <;> simp [Erlang.erlang.«=:=/2», tb, h]

theorem eqx_atom (a b : String) : Erlang.erlang.«=:=/2» (.atom a) (.atom b) = .ok (tb (a = b)) := by
  by_cases h : a = b <;> simp [Erlang.erlang.«=:=/2», tb, h]

theorem add_int (a b : Int) : Erlang.erlang.«+/2» (.integer a) (.integer b) = .ok (.integer (a + b)) := rfl
theorem sub_int (a b : Int) : Erlang.erlang.«-/2» (.integer a) (.integer b) = .ok (.integer (a - b)) := rfl
theorem mul_int (a b : Int) : Erlang.erlang.«*/2» (.integer a) (.integer b) = .ok (.integer (a * b)) := rfl
theorem neg_int (a : Int) : Erlang.erlang.«-/1» (.integer a) = .ok (.integer (-a)) := rfl

theorem guard_tb {α} (p : Prop) [Decidable p] (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (tb p)) body next = if p then body () else next () := by
  by_cases h : p <;> simp [tb, h]

/-- The atom `compare/2` returns for an order. -/
def ordAtom : Ordering → Term
  | .lt => .atom "lt"
  | .eq => .atom "eq"
  | .gt => .atom "gt"

/-- The order of two integers. -/
def icmp (x y : Int) : Ordering := if x < y then .lt else if x = y then .eq else .gt

/-- `L` is the number of decimal digits of the positive integer `c`. -/
def DigitsOf (c L : Nat) : Prop := 10 ^ (L - 1) ≤ c ∧ c < 10 ^ L

/-- A decimal whose adjusted exponent is smaller has the smaller magnitude, once
both coefficients are aligned at the smaller exponent. -/
theorem adj_lt (c1 c2 L1 L2 : Nat) (e1 e2 : Int) (d1 : DigitsOf c1 L1) (d2 : DigitsOf c2 L2)
    (h : e1 + L1 - 1 < e2 + L2 - 1) :
    (c1 : Int) * ((10 ^ (e1 - e2).toNat : Nat) : Int) < (c2 : Int) * ((10 ^ (e2 - e1).toNat : Nat) : Int) := by
  obtain ⟨_, h1⟩ := d1
  obtain ⟨h2, _⟩ := d2
  have step : (e1 - e2).toNat + L1 ≤ L2 - 1 + (e2 - e1).toNat := by omega
  have : c1 * 10 ^ (e1 - e2).toNat < c2 * 10 ^ (e2 - e1).toNat :=
    calc c1 * 10 ^ (e1 - e2).toNat
        < 10 ^ L1 * 10 ^ (e1 - e2).toNat := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
      _ = 10 ^ ((e1 - e2).toNat + L1) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 10 ^ (L2 - 1 + (e2 - e1).toNat) := Nat.pow_le_pow_right (by decide) step
      _ = 10 ^ (L2 - 1) * 10 ^ (e2 - e1).toNat := Nat.pow_add _ _ _
      _ ≤ c2 * 10 ^ (e2 - e1).toNat := Nat.mul_le_mul_right _ h2
  exact_mod_cast this

theorem pos_term (k n : Nat) : 0 < ((k + 1 : Nat) : Int) * ((10 ^ n : Nat) : Int) := by
  have : 0 < 10 ^ n := Nat.pow_pos (by decide)
  exact Int.mul_pos (by omega) (by omega)

/-- A law holds from depth 1 when it holds at every depth `n + 1`. -/
theorem from_depth_one {P : Nat → Prop} (h : ∀ n, P (n + 1)) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth → P depth :=
  ⟨1, fun depth hd => by obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩; exact h n⟩

/-- The exact value `c * 10 ^ e` of a decimal's magnitude. -/
def dval (c : Nat) (e : Int) : Rat := (c : Rat) * (10 : Rat) ^ e

/-- The significand of a normal float. -/
def fmant (v : FiniteFloat) : Nat := 2 ^ 52 + v.fraction.val

/-- The weight of one unit of a normal float's significand. -/
def fulp (v : FiniteFloat) : Rat := (2 : Rat) ^ ((v.exponent.val : Int) - 1075)

/-- The midpoint to the float below a normal float, a quarter unit below at a
power of two above the smallest normal one, half a unit below otherwise. -/
def flo (v : FiniteFloat) : Rat :=
  if v.fraction.val = 0 ∧ 1 < v.exponent.val then ((4 * fmant v - 1 : Nat) : Rat) / 4 * fulp v
  else ((2 * fmant v - 1 : Nat) : Rat) / 2 * fulp v

/-- The midpoint to the float above a normal float. -/
def fhi (v : FiniteFloat) : Rat := ((2 * fmant v + 1 : Nat) : Rat) / 2 * fulp v

/-- `v` is normal and `X` lies between its midpoints, on a midpoint only when the
significand of `v` is even: what `nearest?/2` checks of a positive `X`. -/
def Mid (X : Rat) (v : FiniteFloat) : Prop :=
  v.exponent.val ≠ 0 ∧
  (flo v < X ∨ (flo v = X ∧ fmant v % 2 = 0)) ∧
  (X < fhi v ∨ (X = fhi v ∧ fmant v % 2 = 0))

end DecimalLaws
