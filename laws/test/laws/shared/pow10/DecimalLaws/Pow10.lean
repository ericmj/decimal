module

public import Lynx
public import Elixir.DecimalLaws

@[expose] public section

open Lynx

namespace DecimalLaws

open Elixir.DecimalLaws

/-- The test helper `pow10/1` is `10 ^ n` for every natural `n`. -/
theorem test_pow10 (n : Nat) : «pow10/1» (.integer n) = .ok (.integer ((10 : Int) ^ n)) := by
  induction n with
  | zero => rw [«pow10/1».eq_def]; rfl
  | succ n ih =>
    rw [«pow10/1».eq_def]
    split
    · rename_i h; simp at h; omega
    · simp [ih, Int.pow_succ, Int.mul_comm]

end DecimalLaws
