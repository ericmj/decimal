module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.Digits
public import DecimalLaws.FloatBase

@[expose] public section

open Lynx

namespace DecimalLaws

open Elixir.Decimal

/-- Look up the keys that clause patterns match in `dec` structs. -/
macro "ck_maps" : tactic =>
  `(tactic| dl_maps [Bool.cond_true, Bool.cond_false, Int.natCast_zero, Lynx.Result.pure_eq_ok])

meta section
open Lean Elab Tactic in
/-- Case on the first `tb` condition in the goal of a `Result` computation. -/
elab "ck_split" : tactic => withMainContext do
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

/-- Close a goal `ok atom = ok (ordAtom (icmp x y))` from the facts in context. -/
macro "ck_close" : tactic => `(tactic| (
  simp only [icmp]; (repeat' split) <;>
    simp only [ordAtom, Lynx.Result.ok.injEq, Term.atom.injEq, String.reduceEq, not_true_eq_false,
      Int.zero_mul, Int.mul_zero] at * <;> omega))

theorem ck_coef_length_code (c : Nat) (hc : 1 ≤ c) :
    ∃ L : Nat, «coef_length/1» (.integer c) = .ok (.integer L) ∧ DigitsOf c L :=
  ⟨ndig c, coef_length_nat c, ndig_le c hc, ndig_lt c⟩

theorem ck_add_align_code (c1 e1 c2 e2 : Int) :
    «add_align/4» (.integer c1) (.integer e1) (.integer c2) (.integer e2) =
      .ok (.tuple #[.integer (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)),
        .integer (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))]) := by
  simp only [«add_align/4», eq_int, gt_int, lt_int, guard_tb, sub_int, Lynx.Except.ok_bind,
    Lynx.Except.pure_eq_ok]
  by_cases h1 : e1 = e2
  · subst h1; simp
  · by_cases h2 : e2 < e1
    · obtain ⟨n, hn⟩ : ∃ n : Nat, e1 - e2 = n := ⟨(e1 - e2).toNat, by omega⟩
      simp only [h1, h2, ↓reduceIte, hn, pow10_nat, Lynx.Except.ok_bind, mul_int]
      simp [show (e2 - e1).toNat = 0 by omega]
    · obtain ⟨n, hn⟩ : ∃ n : Nat, e2 - e1 = n := ⟨(e2 - e1).toNat, by omega⟩
      simp only [h1, h2, show e1 < e2 by omega, ↓reduceIte, hn, pow10_nat, Lynx.Except.ok_bind, mul_int]
      simp [show (e1 - e2).toNat = 0 by omega]

theorem ck_cmp_same (D D' : Dispatcher) (hD : D.inner = some D') (s : Int) (hs : s = 1 ∨ s = -1)
    (k1 k2 : Nat) (e1 e2 : Int) :
    «compare/2» D (dec s (k1 + 1 : Nat) e1) (dec s (k2 + 1 : Nat) e2) =
      .ok (ordAtom (icmp (s * ((k1 + 1 : Nat) * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
        (s * ((k2 + 1 : Nat) * ((10 ^ (e2 - e1).toNat : Nat) : Int))))) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  obtain ⟨L1, hL1, d1⟩ := ck_coef_length_code (k1 + 1) (by omega)
  obtain ⟨L2, hL2, d2⟩ := ck_coef_length_code (k2 + 1) (by omega)
  rw [«compare/2».eq_def]
  rcases hs with rfl | rfl <;> ck_maps <;>
  simp only [eqx_int, lt_int, le_int, eq_int, sub_int, add_int, neg_int, ck_add_align_code, hL1, hL2,
    Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind] <;>
  (repeat' ck_split)
  all_goals (simp only [icmp]; (repeat' split) <;>
    simp only [ordAtom, Lynx.Result.ok.injEq, Term.atom.injEq, String.reduceEq, not_true_eq_false,
      Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one] at *)
  all_goals first
    | omega
    | (have := adj_lt _ _ _ _ e1 e2 d1 d2 (by omega); omega)
    | (have := adj_lt _ _ _ _ e2 e1 d2 d1 (by omega); omega)

theorem ck_compare_code (D D' : Dispatcher) (hD : D.inner = some D') (s1 s2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (c1 c2 : Nat) (e1 e2 : Int) :
    «compare/2» D (dec s1 c1 e1) (dec s2 c2 e2) =
      .ok (ordAtom (icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
        (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int))))) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rcases c1 with _ | k1 <;> rcases c2 with _ | k2
  · rw [«compare/2».eq_def]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> ck_maps <;> ck_close
  · have := pos_term k2 (e2 - e1).toNat
    rw [«compare/2».eq_def]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> ck_maps <;> ck_close
  · have := pos_term k1 (e1 - e2).toNat
    rw [«compare/2».eq_def]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> ck_maps <;> ck_close
  · have := pos_term k1 (e1 - e2).toNat
    have := pos_term k2 (e2 - e1).toNat
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact ck_cmp_same _ D' rfl 1 (.inl rfl) k1 k2 e1 e2
    · rw [«compare/2».eq_def]; ck_maps; ck_close
    · rw [«compare/2».eq_def]; ck_maps; ck_close
    · exact ck_cmp_same _ D' rfl (-1) (.inr rfl) k1 k2 e1 e2

/-- `gt?/2` on finite decimals is the order of their aligned coefficients. -/
theorem ck_gt (D D' : Dispatcher) (hD : D.inner = some D') (s1 s2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (c1 c2 : Nat) (e1 e2 : Int) :
    «gt?/2» D (dec s1 c1 e1) (dec s2 c2 e2) =
      .ok (tb (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)) <
        s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))) := by
  simp only [«gt?/2»]
  ck_maps
  simp only [ck_compare_code D D' hD s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)) = A
  generalize s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)) = B
  simp only [icmp]
  (repeat' split) <;> simp [ordAtom, Erlang.erlang.«==/2», tb] <;> omega

/-- `lt?/2` on finite decimals is the order of their aligned coefficients. -/
theorem ck_lt (D D' : Dispatcher) (hD : D.inner = some D') (s1 s2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (c1 c2 : Nat) (e1 e2 : Int) :
    «lt?/2» D (dec s1 c1 e1) (dec s2 c2 e2) =
      .ok (tb (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)) <
        s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)))) := by
  simp only [«lt?/2»]
  ck_maps
  simp only [ck_compare_code D D' hD s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)) = A
  generalize s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)) = B
  simp only [icmp]
  (repeat' split) <;> simp [ordAtom, Erlang.erlang.«==/2», tb] <;> omega

theorem ck_ne_false_nil : Erlang.erlang.«/=/2» (.atom "false") (.atom "nil") = .ok (.atom "true") := by
  simp [Erlang.erlang.«/=/2»]
theorem ck_ne_false_false : Erlang.erlang.«/=/2» (.atom "false") (.atom "false") = .ok (.atom "false") := by
  simp [Erlang.erlang.«/=/2»]
theorem ck_abs (a : Int) : Erlang.erlang.«abs/1» (.integer a) = .ok (.integer a.natAbs) := rfl

theorem ck_range (D D' : Dispatcher) (hD : D.inner = some D') (s : Int) (hs : s = 1 ∨ s = -1)
    (c : Nat) (e : Int) (c1 : 1 ≤ c)
    (lo : 22250738585072014 * 10 ^ (-324 - e).toNat ≤ c * 10 ^ (e + 324).toNat)
    (hi : c * 10 ^ (e - 292).toNat ≤ 17976931348623158 * 10 ^ (292 - e).toNat) :
    Elixir.Decimal.«check_dbl_range/1» D (dec s c e) = .ok (dec s c e) := by
  have hi' : (c : Int) * ((10 ^ (e - 292).toNat : Nat) : Int) ≤
      ((17976931348623158 : Nat) : Int) * ((10 ^ (292 - e).toNat : Nat) : Int) := by
    have := Int.ofNat_le.mpr hi; rw [Int.natCast_mul, Int.natCast_mul] at this; exact this
  have lo' : ((22250738585072014 : Nat) : Int) * ((10 ^ (-324 - e).toNat : Nat) : Int) ≤
      (c : Int) * ((10 ^ (e - -324).toNat : Nat) : Int) := by
    rw [show e - -324 = e + 324 by omega]
    have := Int.ofNat_le.mpr lo; rw [Int.natCast_mul, Int.natCast_mul] at this; exact this
  have hz : (0 : Int) < (c : Int) * ((10 ^ (e - 0).toNat : Nat) : Int) := by
    have : 0 < 10 ^ (e - 0).toNat := Nat.pow_pos (by decide)
    exact Int.mul_pos (by omega) (by omega)
  rcases hs with rfl | rfl
  · have hmax : «dbl_max/1» (.integer 1) = .ok (dec 1 (17976931348623158 : Nat) 292) := rfl
    have hmin : «dbl_min/1» (.integer 1) = .ok (dec 1 (22250738585072014 : Nat) (-324)) := rfl
    have hzero : «zero/1» (.integer 1) = .ok (dec 1 (0 : Nat) 0) := rfl
    simp only [«check_dbl_range/1»]
    ck_maps
    simp only [hmax, hmin, hzero, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      ck_gt D D' hD 1 1 (.inl rfl) (.inl rfl), ck_lt D D' hD 1 1 (.inl rfl) (.inl rfl)]
    simp (disch := omega) only [tb_of_pos, tb_of_neg, ck_ne_false_nil, ck_ne_false_false,
      Lynx.Result.ofExcept_ok, rand_true, rguard_false, Lynx.Result.ok_bind]
  · have hmax : «dbl_max/1» (.integer (-1)) = .ok (dec (-1) (17976931348623158 : Nat) 292) := rfl
    have hmin : «dbl_min/1» (.integer (-1)) = .ok (dec (-1) (22250738585072014 : Nat) (-324)) := rfl
    have hzero : «zero/1» (.integer (-1)) = .ok (dec (-1) (0 : Nat) 0) := rfl
    simp only [«check_dbl_range/1»]
    ck_maps
    simp only [hmax, hmin, hzero, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      ck_gt D D' hD (-1) (-1) (.inr rfl) (.inr rfl), ck_lt D D' hD (-1) (-1) (.inr rfl) (.inr rfl)]
    simp (disch := omega) only [tb_of_pos, tb_of_neg, ck_ne_false_nil, ck_ne_false_false,
      Lynx.Result.ofExcept_ok, rand_true, rguard_false, Lynx.Result.ok_bind]

theorem check_code (D D' : Dispatcher) (hD : D.inner = some D') (s : Int) (hs : s = 1 ∨ s = -1)
    (c : Nat) (e : Int) (c1 : 1 ≤ c)
    (lo : 22250738585072014 * 10 ^ (-324 - e).toNat ≤ c * 10 ^ (e + 324).toNat)
    (hi : c * 10 ^ (e - 292).toNat ≤ 17976931348623158 * 10 ^ (292 - e).toNat) :
    Elixir.Decimal.«check_dbl_min_max/1» D (dec s c e) = .ok (dec s c e) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [«check_dbl_min_max/1»]
  ck_maps
  simp only [coef_length_nat, add_int, sub_int, ck_abs, lt_int, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind]
  by_cases h : (((e + (ndig (k + 1) : Int) - 1).natAbs : Nat) : Int) < 308
  · simp only [tb_of_pos h]
  · simp only [tb_of_neg h]
    exact ck_range D D' hD s hs (k + 1) e c1 lo hi

end DecimalLaws
