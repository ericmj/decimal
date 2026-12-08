module

public import Lynx
public import Lynx.Modules.Erlang.erlang

@[expose] public section

open Lynx

/-!
Lemmas about the Erlang terms and guards that the translated comparison code
evaluates, stated without the translated code. Integer comparisons return
`tb p`, the boolean atom of a proposition, so that proofs can case on `p`, and
the facts about decimal digits and powers of ten that the laws need are stated
over natural numbers for `omega`.
-/

namespace DecimalLaws

/-- The boolean atom of a decidable proposition. -/
def tb (p : Prop) [Decidable p] : Term := if p then .atom "true" else .atom "false"

theorem tb_of_pos {p : Prop} [Decidable p] (h : p) : tb p = .atom "true" := by simp [tb, h]
theorem tb_of_neg {p : Prop} [Decidable p] (h : ¬p) : tb p = .atom "false" := by simp [tb, h]
theorem tb_true : tb True = .atom "true" := by simp [tb]
theorem tb_false : tb False = .atom "false" := by simp [tb]

theorem ifn {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) : (if p then a else b) = b := by
  simp [h]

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

theorem min_int (a b : Int) : Erlang.erlang.«min/2» (.integer a) (.integer b) = .ok (.integer (min a b)) := by
  simp only [Erlang.erlang.«min/2», Term.compare_integers, Int.compare_eq_ite_lt]
  by_cases h : a < b
  · simp [h, Int.min_def, show a ≤ b by omega]
  · by_cases h' : a = b
    · subst h'; simp
    · simp [h, h', Int.min_def, show ¬a ≤ b by omega]

theorem guard_tb {α} (p : Prop) [Decidable p] (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (tb p)) body next = if p then body () else next () := by
  by_cases h : p <;> simp [tb, h]

-- Not `defeq` theorems, so that `simp` does not recheck the translated bodies
-- it rewrites by unfolding.
theorem eguard_true {α} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "true")) body next = body () := id rfl
theorem eguard_false {α} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "false")) body next = next () := id rfl
theorem rguard_true {α} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "true")) body next = body () := id rfl
theorem rguard_false {α} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "false")) body next = next () := id rfl
theorem rand_true (r : Result) (b : Bool) : Result.andAlso (.ok (.atom "true")) r b = r := id rfl
theorem rand_false (r : Result) (b : Bool) :
    Result.andAlso (.ok (.atom "false")) r b = .ok (.atom "false") := id rfl

/-- The atom `compare/2` returns for an order. -/
def ordAtom : Ordering → Term
  | .lt => .atom "lt"
  | .eq => .atom "eq"
  | .gt => .atom "gt"

/-- The order of two integers. -/
def icmp (x y : Int) : Ordering := if x < y then .lt else if x = y then .eq else .gt

theorem ordAtom_eq_self (o : Ordering) :
    Erlang.erlang.«==/2» (ordAtom o) (ordAtom o) = .ok Term.true := by
  cases o <;> simp [Erlang.erlang.«==/2», ordAtom]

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

/-- A dispatcher of a program's table one level down from depth `n + 1`. -/
theorem ofTable_inner (table : Term.FunTable) (n : Nat) :
    (Dispatcher.ofTable table (n + 1)).inner = some (Dispatcher.ofTable table n) := rfl

end DecimalLaws
