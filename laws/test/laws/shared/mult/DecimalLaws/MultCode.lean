module

public import Lynx
public import Elixir.Decimal
public import Erlang.program
public import DecimalLaws.Context1

@[expose] public section

open Lynx

/-!
With a level of call depth, `mult/2` of two finite decimals builds the exact
product and calls `context/1` on it (`mult_code`), which returns a
representable product as is (`mult_exact_writes`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem mult_code (n : Nat) (s1 e1 s2 e2 : Int) (c1 c2 : Nat) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n)
        (dec (if s1 = s2 then 1 else -1) (c1 * c2 : Nat) (e1 + e2)) := by
  rw [ofTable_succ, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Result.pure_eq_ok, Int.natCast_mul]
  by_cases h : s1 = s2 <;> simp only [h, ↓reduceIte, Term.«true», Term.«false», rok_bind]

theorem mult_sign (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    s1 * s2 = if s1 = s2 then 1 else -1 := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl

theorem mult_sign_cases (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    s1 * s2 = 1 ∨ s1 * s2 = -1 := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp

/-- `mult/2` of two finite decimals whose exact product is representable
returns that product. -/
theorem mult_exact_writes (n : Nat) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (lt : c1 * c2 < 10 ^ 34) (lo : -6176 ≤ e1 + e2)
    (hi : e1 + e2 ≤ 6111) :
    Writes («mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2))
      (dec (s1 * s2) (c1 * c2 : Nat) (e1 + e2)) := by
  rw [mult_code, ← mult_sign s1 s2 hs1 hs2]
  exact context1_rep _ _ _ _ lt lo hi

end DecimalLaws
