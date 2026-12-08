module

public import DecimalLaws.SumSign
public import DecimalLaws.Compare
public import Elixir.Decimal.CompareLawsTest
public import Erlang.program

@[expose] public section

open Lynx

/-!
`Decimal.compare/3` on finite decimals and a threshold of sign `1`. With all
three exponents equal it orders the difference of the first two coefficients
against the third. Otherwise it aligns all three at their smallest exponent
when the exponents span at most 104, and orders the difference the same way;
beyond that it takes the signs of `x - t - y` and `x + t - y` from `sum_sign/1`
(`sum_sign_three`). Each way gives `tcmp`, which is what the test's
`threshold_compare/3` computes too (`compare3_code`, `threshold_compare_code`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The atom `compare/3` returns for the difference `d` of two numbers against
the threshold `t`, all aligned at one exponent. -/
def tcmp (d t : Int) : Term := if t < d then .atom "gt" else if d < -t then .atom "lt" else .atom "eq"

theorem tcmp_guards (d t : Int) :
    ((Result.ok (tb (t < d))).guard (fun _ => Result.ok (.atom "gt")) fun _ =>
      (Result.ok (tb (d < -t))).guard (fun _ => Result.ok (.atom "lt")) fun _ => Result.ok (.atom "eq")) =
      Result.ok (tcmp d t) := by
  unfold tcmp
  by_cases h1 : t < d
  · simp only [tb_of_pos h1, rguard_true, ite_eq_left h1]
  · by_cases h2 : d < -t
    · simp only [tb_of_neg h1, tb_of_pos h2, rguard_true, rguard_false, ite_eq_right h1, ite_eq_left h2]
    · simp only [tb_of_neg h1, tb_of_neg h2, rguard_false, ite_eq_right h1, ite_eq_right h2]

theorem and_tb (p q : Prop) [Decidable p] [Decidable q] :
    Erlang.erlang.«and/2» (tb p) (tb q) = .ok (tb (p ∧ q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [tb, hp, hq, Erlang.erlang.«and/2»]

theorem sign_pos_iff' (a : Int) : 0 < a.sign ↔ 0 < a := by
  rcases Int.lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h]; omega

theorem sign_neg_iff' (a : Int) : a.sign < 0 ↔ a < 0 := by
  rcases Int.lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h]; omega

theorem sum_sign_three (D : Dispatcher) (B a1 a2 a3 : Int) (c1 c2 c3 : Nat) (e1 e2 e3 : Int)
    (h1 : a1 = 1 ∨ a1 = -1) (h2 : a2 = 1 ∨ a2 = -1) (h3 : a3 = 1 ∨ a3 = -1)
    (b1 : B ≤ e1) (b2 : B ≤ e2) (b3 : B ≤ e3) :
    «sum_sign/1» D (Term.list [Term.tuple #[.integer a1, .integer c1, .integer e1],
      Term.tuple #[.integer a2, .integer c2, .integer e2], Term.tuple #[.integer a3, .integer c3, .integer e3]]) =
      .ok (.integer (a1 * c1 * 10 ^ (e1 - B).toNat + (a2 * c2 * 10 ^ (e2 - B).toNat +
        (a3 * c3 * 10 ^ (e3 - B).toNat + 0))).sign) :=
  sum_sign1_code D B [(a1, c1, e1), (a2, c2, e2), (a3, c3, e3)] (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil]; rintro t (rfl | rfl | rfl | h) <;> simp_all)
    (by simp only [List.mem_cons, List.not_mem_nil]; rintro t (rfl | rfl | rfl | h) <;> simp_all)

theorem compare3_code (D D' : Dispatcher) (hD : D.inner = some D') (s1 s2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (c1 c2 c3 : Nat) (e1 e2 e3 : Int) :
    «compare/3» D (dec s1 c1 e1) (dec s2 c2 e2) (dec 1 c3 e3) =
      .ok (tcmp (s1 * c1 * 10 ^ (e1 - min (min e1 e2) e3).toNat - s2 * c2 * 10 ^ (e2 - min (min e1 e2) e3).toNat)
        (c3 * 10 ^ (e3 - min (min e1 e2) e3).toNat)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [«compare/3».eq_def]
  cmp_maps
  simp only [eqx_int, Erlang.erlang.«is_integer/1», Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, rand_true,
    Term.«true», eqx_atom, Lynx.Result.tryWith_ok, mul_int, sub_int, neg_int, Int.one_mul]
  by_cases hA : e2 = e1 ∧ e3 = e1
  · obtain ⟨rfl, rfl⟩ := hA
    simp only [tb_true]
    simp only [Erlang.erlang.«and/2», Lynx.Result.ofExcept_ok, rguard_true, gt_int, lt_int, Lynx.Result.tryWith_ok,
      rok_bind, Term.«true», tcmp_guards]
    simp
  · simp only [and_tb, Lynx.Result.ofExcept_ok, rok_bind,
      tb_of_neg (show ¬(e2 = e1 ∧ e3 = e1 ∧ True) by simpa using hA), rguard_false, rguard_true, min_int, max_int]
    simp only [sub_int, le_int, Lynx.Result.ofExcept_ok, rok_bind]
    have m1 : min (min e1 e2) e3 ≤ e1 := by omega
    have m2 : min (min e1 e2) e3 ≤ e2 := by omega
    have m3 : min (min e1 e2) e3 ≤ e3 := by omega
    by_cases close : max (max e1 e2) e3 - min (min e1 e2) e3 ≤ 104
    · simp only [tb_of_pos close, pow10_int _ (Int.sub_nonneg.mpr m1), pow10_int _ (Int.sub_nonneg.mpr m2),
        pow10_int _ (Int.sub_nonneg.mpr m3), Lynx.Result.ofExcept_ok, rok_bind, mul_int, sub_int, neg_int, gt_int,
        lt_int, Lynx.Result.tryWith_ok, tcmp_guards]
    · simp only [tb_of_neg close]
      rw [sum_sign_three D' _ s1 (-1) (-s2) c1 c3 c2 e1 e3 e2 hs1 (.inr rfl) (by omega) m1 m3 m2]
      rw [sum_sign_three D' _ s1 1 (-s2) c1 c3 c2 e1 e3 e2 hs1 (.inl rfl) (by omega) m1 m3 m2]
      simp only [Lynx.Result.ofExcept_ok, rok_bind, gt_int, lt_int, sign_pos_iff', sign_neg_iff', Int.neg_mul,
        Int.one_mul, Int.add_zero]
      generalize s1 * ↑c1 * 10 ^ (e1 - min (min e1 e2) e3).toNat = X
      generalize s2 * ↑c2 * 10 ^ (e2 - min (min e1 e2) e3).toNat = Y
      generalize (c3 : Int) * 10 ^ (e3 - min (min e1 e2) e3).toNat = T
      unfold tcmp
      by_cases g : 0 < X + (-T + -Y)
      · simp only [tb_of_pos g, ite_eq_left (show T < X - Y by omega)]
      · by_cases l : X + (T + -Y) < 0
        · simp only [tb_of_neg g, tb_of_pos l, ite_eq_right (show ¬T < X - Y by omega),
            ite_eq_left (show X - Y < -T by omega)]
        · simp only [tb_of_neg g, tb_of_neg l, ite_eq_right (show ¬T < X - Y by omega),
            ite_eq_right (show ¬X - Y < -T by omega)]

open Elixir.Decimal.CompareLawsTest in
theorem threshold_compare_code (s1 s2 s3 : Int) (c1 c2 c3 : Nat) (e1 e2 e3 : Int) :
    «threshold_compare/3» (dec s1 c1 e1) (dec s2 c2 e2) (dec s3 c3 e3) =
      .ok (tcmp (s1 * c1 * 10 ^ (e1 - min (min e1 e2) e3).toNat - s2 * c2 * 10 ^ (e2 - min (min e1 e2) e3).toNat)
        (c3 * 10 ^ (e3 - min (min e1 e2) e3).toNat)) := by
  rw [«threshold_compare/3»]
  cmp_maps
  simp only [min_int, mul_int, sub_int, Lynx.Except.ok_bind]
  rw [show e1 - min (min e1 e2) e3 = ((e1 - min (min e1 e2) e3).toNat : Int) by omega,
    show e2 - min (min e1 e2) e3 = ((e2 - min (min e1 e2) e3).toNat : Int) by omega,
    show e3 - min (min e1 e2) e3 = ((e3 - min (min e1 e2) e3).toNat : Int) by omega]
  simp only [test_pow10, Lynx.Except.ok_bind, mul_int, sub_int, gt_int, neg_int, lt_int]
  simp only [Int.toNat_natCast]
  generalize s1 * ↑c1 * 10 ^ (e1 - min (min e1 e2) e3).toNat = X
  generalize s2 * ↑c2 * 10 ^ (e2 - min (min e1 e2) e3).toNat = Y
  generalize (c3 : Int) * 10 ^ (e3 - min (min e1 e2) e3).toNat = T
  unfold tcmp
  by_cases g : T < X - Y
  · simp [g, tb_true]
  · by_cases l : X - Y < -T
    · simp [g, l, tb_true, tb_false]
    · simp [g, l, tb_false]

open Elixir.Decimal.CompareLawsTest in
theorem compare_threshold (x y t : Term)
    (requires : «compare_threshold:requires/3» x y t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «compare_threshold:ensures/3» Erlang.program.fun_table depth x y t) =
        Lynx.Outcome.ok Term.true := by
  simp only [«compare_threshold:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hx, hy⟩, ht⟩, h1⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec hx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec hy
  obtain ⟨s3, c3, e3, -, rfl⟩ := finite_spec ht
  have : s3 = 1 := by
    by_cases h : s3 = 1
    · exact h
    · simp [Erlang.erlang.«element/2», Erlang.erlang.«==/2», h] at h1
  subst this
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «compare_threshold:ensures/3», decimal_tuple, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, compare3_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, threshold_compare_code,
    Erlang.erlang.«==/2_self», Lynx.sequential_ok]

end DecimalLaws
