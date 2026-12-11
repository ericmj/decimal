module

public import DecimalLaws.Laws
public import DecimalLaws.MultCode
public import DecimalLaws.Add
public import DecimalLaws.Align

@[expose] public section

open Lynx

/-!
`Decimal.compare/2` and `Decimal.mult/2` on integers. Each converts an integer
argument with `decimal/1`, which calls `new/1` (`decimal_int`), and calls
itself one level of call depth down on the structs `newT`. Both have exponent
zero, so `compare/2` orders the signed coefficients (`compare_new_code`), and
`mult/2` builds the exact product and returns it from `context/1` when it has
at most 34 digits (`mult_integers_writes`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem decimal_int (d : Dispatcher) (i : Int) : «decimal/1» d (.integer i) = .ok (newT (sgn i) i.natAbs) := by
  rw [«decimal/1»]
  simp only [Term.getMapKeys, new_int]

theorem mult_int_code (n : Nat) (a b : Int) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (.integer a) (.integer b) =
      «mult/2» (Dispatcher.ofTable Erlang.program.fun_table n) (newT (sgn a) a.natAbs) (newT (sgn b) b.natAbs) := by
  rw [ofTable_succ, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [decimal_int, Result.ofExcept_ok, rok_bind]

theorem mult_new_code (n : Nat) (s1 s2 : Int) (c1 c2 : Nat) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n)
        (dec (if s1 = s2 then 1 else -1) (c1 * c2 : Nat) 0) := by
  rw [ofTable_succ, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Result.pure_eq_ok, Int.natCast_mul]
  by_cases h : s1 = s2 <;> simp only [h, ↓reduceIte, Term.«true», Term.«false», rok_bind, Int.add_zero] <;> rfl

theorem sgn_cases' (v : Int) : sgn v = 1 ∨ sgn v = -1 := by
  unfold sgn; split <;> simp

theorem mult_integers_writes (n : Nat) (a b : Int) (lt : (a * b).natAbs < 10 ^ 34) :
    Writes («mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 2)) (.integer a) (.integer b))
      (dec (sgn a * sgn b) (a.natAbs * b.natAbs : Nat) 0) := by
  rw [mult_int_code, mult_new_code, ← mult_sign _ _ (sgn_cases' a) (sgn_cases' b)]
  exact context1_rep _ _ _ _ (by rw [← Int.natAbs_mul]; exact lt) (by decide) (by decide)

open Elixir.Decimal.IntegerLawsTest in
theorem mult_integers (a b : Term)
    (requires : «mult_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_integers:ensures/2» Erlang.program.fun_table depth a b) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_integers:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨ha, hb⟩, hlt⟩ := requires
  obtain ⟨i, rfl⟩ := is_integer_spec ha
  obtain ⟨j, rfl⟩ := is_integer_spec hb
  have lt : (i * j).natAbs < 10 ^ 34 := by
    simp only [Erlang.erlang.«*/2_integers», Erlang.erlang.«abs/1», Lynx.Except.ok_bind,
      Erlang.erlang.«</2_integers»] at hlt
    by_cases q : ((i * j).natAbs : Int) < 10000000000000000000000000000000000
    · omega
    · simp [q] at hlt
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «mult_integers:ensures/2»]
  apply writes_bind (mult_integers_writes n i j lt)
  simp only [to_integer_dec, Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«==/2_integers»]
  have : sgn i * sgn j * ((i.natAbs * j.natAbs : Nat) : Int) = i * j := by
    rw [Int.natCast_mul, show sgn i * sgn j * ((i.natAbs : Int) * j.natAbs) =
      (sgn i * i.natAbs) * (sgn j * j.natAbs) by
        simp only [Int.mul_assoc, Int.mul_left_comm (sgn j)], sgn_mul_natAbs, sgn_mul_natAbs]
  simp only [this, ↓reduceIte]
  exact writes_ok _

/-- Look up the keys that clause patterns match in literal maps. -/
macro "cmp_maps" : tactic =>
  `(tactic| dl_maps [Bool.cond_true, Bool.cond_false, Int.natCast_zero, Lynx.Result.pure_eq_ok])

meta section
open Lean Elab Tactic in
/-- Case on the first `tb` condition in the goal of a `Result` computation. -/
elab "cmp_split" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := tgt.find? (·.isAppOfArity ``DecimalLaws.tb 2) | throwError "no tb left"
  let stx ← Lean.Elab.Term.exprToSyntax (e.getArg! 0)
  evalTactic (← `(tactic| by_cases htb : $stx <;>
    simp only [DecimalLaws.tb_of_pos, DecimalLaws.tb_of_neg, htb, not_false_eq_true,
      DecimalLaws.rguard_true, DecimalLaws.rguard_false, DecimalLaws.rand_true, DecimalLaws.rand_false,
      Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Lynx.Result.pure_eq_ok, Lynx.Result.tryWith_ok,
      DecimalLaws.eqx_atom, String.reduceEq, DecimalLaws.tb_false, DecimalLaws.tb_true,
      DecimalLaws.neg_int, Int.neg_neg]))
end

theorem compare_int_code (n : Nat) (a b : Int) :
    «compare/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (.integer a) (.integer b) =
      «compare/2» (Dispatcher.ofTable Erlang.program.fun_table n) (newT (sgn a) a.natAbs)
        (newT (sgn b) b.natAbs) := by
  rw [ofTable_succ, «compare/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [decimal_int, Result.ofExcept_ok, rok_bind]

theorem compare_new_code (n : Nat) (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (c1 c2 : Nat) :
    «compare/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) =
      .ok (ordAtom (icmp (s1 * c1) (s2 * c2))) := by
  rw [ofTable_succ, «compare/2».eq_def]
  dsimp only [Dispatcher.step]
  rcases c1 with _ | k1 <;> rcases c2 with _ | k2 <;>
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> cmp_maps
  all_goals try simp only [eqx_int, lt_int, le_int, eq_int, sub_int, neg_int, add_align_code,
    Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one,
    Int.mul_one, tb_true, rguard_true]
  all_goals (repeat' cmp_split)
  all_goals (simp only [icmp]; (repeat' split) <;>
    simp only [ordAtom, Lynx.Result.ok.injEq, Term.atom.injEq, String.reduceEq, not_true_eq_false,
      Int.mul_zero] at * <;> omega)

open Elixir.Decimal.IntegerLawsTest in
theorem integer_order_code (a b : Int) :
    «integer_order/2» (.integer a) (.integer b) = .ok (ordAtom (icmp a b)) := by
  simp only [«integer_order/2», lt_int, gt_int, guard_tb, icmp]
  by_cases h1 : a < b
  · simp [h1, ordAtom]
  · by_cases h2 : b < a
    · simp [h1, h2, ordAtom, show ¬ a = b by omega]
    · simp [ordAtom, show a = b by omega]

open Elixir.Decimal.IntegerLawsTest in
theorem compare_integers (a b : Term)
    (requires : «compare_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «compare_integers:ensures/2» Erlang.program.fun_table depth a b) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«compare_integers:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨ha, hb⟩ := requires
  obtain ⟨i, rfl⟩ := is_integer_spec ha
  obtain ⟨j, rfl⟩ := is_integer_spec hb
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «compare_integers:ensures/2», compare_int_code,
    compare_new_code n _ _ (sgn_cases' i) (sgn_cases' j), sgn_mul_natAbs, integer_order_code,
    Lynx.Result.ofExcept_ok, rok_bind, Erlang.erlang.«==/2_self», Lynx.sequential_ok]

end DecimalLaws
