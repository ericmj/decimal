module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Pure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

namespace DecimalLaws
open Elixir.Decimal

/-- The sign `add_sign/4` gives a sum under the default rounding. -/
def addSignM (s1 s2 x : Int) : Int :=
  if 0 < x then 1 else if x < 0 then -1 else if s1 = -1 ∧ s2 = -1 then -1 else 1

theorem addSignM_comm (s1 s2 x : Int) : addSignM s1 s2 x = addSignM s2 s1 x := by
  unfold addSignM; by_cases h : s1 = -1 ∧ s2 = -1 <;> by_cases h' : s2 = -1 ∧ s1 = -1 <;> simp_all <;> omega

theorem addSignM_cases (s1 s2 x : Int) : addSignM s1 s2 x = 1 ∨ addSignM s1 s2 x = -1 := by
  unfold addSignM; split <;> (try split) <;> (try split) <;> simp

theorem ctx_keys_rounding_single (F : Term) :
    Term.getMapKeys [.atom "rounding"] (ctxF F) = [.atom "half_up"] := id rfl

theorem add_sign_ok (s1 s2 x : Int) (F : Term) :
    «add_sign/4» (.integer s1) (.integer s2) (.integer x) (ctxF F) = .ok (.integer (addSignM s1 s2 x)) := by
  rw [«add_sign/4»]
  simp only [cmp_gt, cmp_lt, cmp_eq, cmp_ne, Lynx.Except.ok_bind, andAlso_bool, ctx_keys_rounding_single,
    Lynx.Except.pure_eq_ok, eq_atoms]
  unfold addSignM
  by_cases h1 : 0 < x
  · simp [h1]
  by_cases h2 : x < 0
  · simp [h1, h2]
  by_cases h3 : s1 = -1 ∧ s2 = -1
  · simp [h1, h2, h3]
  · simp only [h1, h2, h3, decide_false, boolT_false, ite_false]
    have : (decide (s1 = -1) && decide (s2 = -1)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [this, andAlso_bool]

def scaleM (c : Nat) (e base : Int) : Nat × Bool :=
  if base ≤ e then (c * 10 ^ (e - base).toNat, false)
  else if ndig c ≤ (base - e).toNat then (0, true)
  else (c / 10 ^ (base - e).toNat, decide (c % 10 ^ (base - e).toNat ≠ 0))

theorem scale_ok (c : Nat) (c0 : c ≠ 0) (e base : Int) :
    «add_scale_to_base/3» (.integer c) (.integer e) (.integer base) =
      .ok (.tuple #[.integer (scaleM c e base).1, boolT (scaleM c e base).2]) := by
  rw [«add_scale_to_base/3».eq_def]
  split
  · rename_i h; simp at h; omega
  · simp only [Lynx.Except.guard_ok, cmp_ge]
    unfold scaleM
    by_cases h : base ≤ e
    · simp only [h, decide_true, boolT_true, Lynx.Except.tryWith_ok, Erlang.erlang.«-/2_integers»,
        Lynx.Except.ok_bind, ite_true]
      rw [pow10_int _ (by omega)]
      simp [boolT]
    · simp only [h, decide_false, boolT_false, Lynx.Except.tryWith_ok, Erlang.erlang.«-/2_integers»,
        Lynx.Except.ok_bind, ite_false, coef_length_nat, cmp_ge]
      obtain ⟨m, hm⟩ : ∃ m : Nat, base - e = m := ⟨(base - e).toNat, by omega⟩
      rw [hm, Int.toNat_natCast]
      simp only [Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq]
      by_cases h2 : ndig c ≤ m
      · have h2' : (ndig c : Int) ≤ m := by omega
        simp [h2, h2', boolT]
      · have h2' : ¬ (ndig c : Int) ≤ m := by omega
        simp only [h2, h2', decide_false, boolT_false, ite_false, Lynx.Except.pure_eq_ok, pow10_nat]
        have e2 : ((10:Int) ^ m) = ((10 ^ m : Nat) : Int) := by simp
        have pos : 10 ^ m ≠ 0 := by simp
        simp only [Lynx.Except.ok_bind, e2, div_nat _ _ pos, rem_nat _ _ pos, cmp_ne]
        simp [boolT]
        by_cases z : c % 10 ^ m = 0
        · have : (c : Int) % 10 ^ m = 0 := by exact_mod_cast z
          simp [z, this]
        · have : ¬ (c : Int) % 10 ^ m = 0 := fun h => z (by exact_mod_cast h)
          simp [z, this]

def intSign (x : Int) : Int := if 0 < x then 1 else if x < 0 then -1 else 0

theorem integer_sign_ok (x : Int) : «integer_sign/1» (.integer x) = .ok (.integer (intSign x)) := by
  unfold intSign
  simp only [«integer_sign/1», Lynx.Except.guard_ok, cmp_gt, cmp_lt]
  by_cases h1 : 0 < x
  · simp [h1]
  by_cases h2 : x < 0
  · simp [h1, h2]
  · simp [h1, h2]

def stickyM (sum tail : Int) (st : Bool) : Int × Bool :=
  if st then
    (if intSign sum = 0 then tail else if intSign sum = tail then sum else sum - intSign sum, true)
  else (sum, false)

theorem add_sticky_ok (sum tail : Int) (st : Bool) :
    «add_sticky/3» (.integer sum) (.integer tail) (boolT st) =
      .ok (.tuple #[.integer (stickyM sum tail st).1, boolT (stickyM sum tail st).2]) := by
  cases st
  · simp [«add_sticky/3», stickyM, boolT]
  · simp only [«add_sticky/3», boolT_true, integer_sign_ok, Lynx.Except.ok_bind, cmp_eq, stickyM, ite_true]
    by_cases h1 : intSign sum = 0
    · simp [h1]
    by_cases h2 : intSign sum = tail
    · subst h2; simp [h1]
    · simp [h1, h2]

def alignM (c1 : Nat) (e1 : Int) (c2 : Nat) (e2 : Int) : Nat × Nat :=
  if e2 < e1 then (c1 * 10 ^ (e1 - e2).toNat, c2) else (c1, c2 * 10 ^ (e2 - e1).toNat)

theorem add_align_ok (c1 : Nat) (e1 : Int) (c2 : Nat) (e2 : Int) (ne : e1 ≠ e2) :
    «add_align/4» (.integer c1) (.integer e1) (.integer c2) (.integer e2) =
      .ok (.tuple #[.integer (alignM c1 e1 c2 e2).1, .integer (alignM c1 e1 c2 e2).2]) := by
  simp only [«add_align/4», Lynx.Except.guard_ok, cmp_eq, cmp_gt, cmp_lt, ne, decide_false, boolT_false,
    Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq]
  unfold alignM
  by_cases h : e2 < e1
  · simp only [h, decide_true, boolT_true, ite_true, Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
    rw [pow10_int _ (by omega)]
    simp
  · have h' : e1 < e2 := by omega
    simp only [h, h', decide_true, decide_false, boolT_true, boolT_false, ite_true, ite_false,
      Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, Term.atom.injEq, String.reduceEq, imp_self,
      reduceCtorEq]
    rw [pow10_int _ (by omega)]
    simp

theorem alignM_comm (c1 : Nat) (e1 : Int) (c2 : Nat) (e2 : Int) (ne : e1 ≠ e2) :
    alignM c2 e2 c1 e1 = ((alignM c1 e1 c2 e2).2, (alignM c1 e1 c2 e2).1) := by
  unfold alignM
  by_cases h : e2 < e1
  · have : ¬ e1 < e2 := by omega
    simp [h, this]
  · have : e1 < e2 := by omega
    simp [h, this]

def adjE (c : Nat) (e : Int) : Int := e + ndig c - 1

theorem add_bounded_q_ok (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (F : Term) :
    «add_bounded?/3» (dec s1 c1 e1) (dec s2 c2 e2) (ctxF F) =
      .ok (boolT (decide (36 < (adjE c1 e1 - adjE c2 e2).natAbs))) := by
  simp only [«add_bounded?/3», dec_keys_struct, dec_keys3, coef_length_nat, Lynx.Except.ok_bind,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», ctx_keys_precision, Lynx.Except.pure_eq_ok,
    cmp_gt]
  simp only [Erlang.erlang.«abs/1», adjE, Lynx.Except.ok_bind, cmp_gt]
  congr 3
  simp
  omega

theorem add_bounded_order_ok (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (h1 : c1 ≠ 0)
    (h2 : c2 ≠ 0) :
    «add_bounded_order/2» (dec s1 c1 e1) (dec s2 c2 e2) =
      .ok (if adjE c2 e2 ≤ adjE c1 e1 then .tuple #[dec s1 c1 e1, dec s2 c2 e2]
        else .tuple #[dec s2 c2 e2, dec s1 c1 e1]) := by
  have h1' : (c1 : Int) ≠ 0 := by omega
  have h2' : (c2 : Int) ≠ 0 := by omega
  simp only [«add_bounded_order/2», dec_keys_coef, dec_keys_struct]
  split
  · rename_i heq; simp at heq; omega
  split
  · rename_i heq; simp at heq; omega
  simp only [dec_keys3, coef_length_nat, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»,
    Erlang.erlang.«-/2_integers», cmp_ge, Lynx.Except.pure_eq_ok]
  unfold adjE
  by_cases h : e2 + (ndig c2 : Int) - 1 ≤ e1 + ndig c1 - 1
  · simp [h]
  · simp [h]

/-- The operands `add_bounded/3` passes to the context, from the operand with
the larger adjusted exponent and the other one. -/
def boundedM (hs : Int) (hc : Nat) (he : Int) (ls : Int) (lc : Nat) (le : Int) (s1 s2 : Int) :
    Int × Nat × Int × Bool :=
  let base := min he (adjE hc he - 36 + 1)
  let H := (scaleM hc he base).1
  let L := scaleM lc le base
  let st := stickyM (hs * H + ls * L.1) ls L.2
  (addSignM s1 s2 st.1, st.1.natAbs, base, st.2)

theorem dec_keys_coef1 (s c e : Int) : Term.getMapKeys [.atom "coef"] (dec s c e) = [.integer c] := id rfl
theorem dec_keys_sign1 (s c e : Int) : Term.getMapKeys [.atom "sign"] (dec s c e) = [.integer s] := id rfl

theorem scaleM_high (c : Nat) (e base : Int) (h : base ≤ e) : (scaleM c e base).2 = false := by
  simp [scaleM, h]

theorem add_bounded_ok (D : Dispatcher) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (F : Term) :
    «add_bounded/3» D (dec s1 c1 e1) (dec s2 c2 e2) (ctxF F) =
      (let r := if adjE c2 e2 ≤ adjE c1 e1 then boundedM s1 c1 e1 s2 c2 e2 s1 s2
        else boundedM s2 c2 e2 s1 c1 e1 s1 s2
       «context/4» D (dec r.1 r.2.1 r.2.2.1) .nil (boolT r.2.2.2) (ctxF F)) := by
  simp only [«add_bounded/3», dec_keys_struct, add_bounded_order_ok s1 c1 e1 s2 c2 e2 h1 h2]
  have hm1 : ∀ x, (scaleM c1 e1 (min e1 x)).2 = false := fun x => scaleM_high _ _ _ (Int.min_le_left _ _)
  have hm2 : ∀ x, (scaleM c2 e2 (min e2 x)).2 = false := fun x => scaleM_high _ _ _ (Int.min_le_left _ _)
  by_cases o : adjE c2 e2 ≤ adjE c1 e1
  all_goals
    simp only [o, ite_true, ite_false, Result.ofExcept_ok, rok_bind, ctx_keys_precision, Result.pure_eq_ok,
      Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«*/2_integers», dec_keys_exp,
      dec_keys3, dec_keys_coef1, dec_keys_sign1, coef_length_nat, min_int, scale_ok c1 h1, scale_ok c2 h2,
      hm1, hm2, boolT_false, add_sticky_ok, add_sign_ok, Erlang.erlang.«abs/1»]
    simp only [boundedM, adjE, dec]
    rfl

/-- The operand `add_zero/3` passes to the context for a zero with exponent `ze`. -/
def zeroM (ze s : Int) (c : Nat) (e : Int) : Int × Nat × Int :=
  if e ≤ ze then (s, c, e)
  else if 36 < e - ze then (s, (scaleM c e (min e (adjE c e - 36 + 1))).1, min e (adjE c e - 36 + 1))
  else (s, c * 10 ^ (e - ze).toNat, ze)

theorem add_zero_ok (D : Dispatcher) (zs ze s : Int) (c : Nat) (e : Int) (h : c ≠ 0) (F : Term) :
    «add_zero/3» D (dec zs 0 ze) (dec s c e) (ctxF F) =
      (let r := zeroM ze s c e
       «context/4» D (dec r.1 r.2.1 r.2.2) .nil (boolT false) (ctxF F)) := by
  have hm : ∀ x, (scaleM c e (min e x)).2 = false := fun x => scaleM_high _ _ _ (Int.min_le_left _ _)
  simp only [«add_zero/3», dec_keys3, dec_keys_struct, dec_keys4, Result.ofExcept_ok, rok_bind, cmp_ge]
  unfold zeroM
  by_cases z1 : e ≤ ze
  · simp [z1]
  · simp only [z1, decide_false, boolT_false, ite_false, Erlang.erlang.«-/2_integers», Result.ofExcept_ok,
      rok_bind, ctx_keys_precision, Result.pure_eq_ok, Erlang.erlang.«+/2_integers», cmp_gt]
    by_cases z2 : 36 < e - ze
    · simp only [show (34 + 2 : Int) < e - ze by omega, z2, decide_true, boolT_true, ite_true]
      simp only [«add_bounded_zero/2», dec_keys_struct, ctx_keys_precision, Result.pure_eq_ok, rok_bind,
        Result.ofExcept_ok, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», dec_keys_exp,
        dec_keys3, coef_length_nat, min_int, dec_keys_coef1, scale_ok c h, hm, boolT_false, dec_keys_sign1]
      simp only [adjE, dec]
      rfl
    · simp only [show ¬ (34 + 2 : Int) < e - ze by omega, z2, decide_false, boolT_false, ite_false]
      rw [pow10_int _ (by omega)]
      simp only [Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers», Result.pure_eq_ok]
      simp only [dec]
      push_cast
      rfl

theorem add_coefs_ok (D : Dispatcher) (s1 c1 s2 c2 e : Int) (F : Term) :
    «add_coefs/6» D (.integer s1) (.integer c1) (.integer s2) (.integer c2) (.integer e) (ctxF F) =
      «context/4» D (dec (addSignM s1 s2 (s1 * c1 + s2 * c2)) (s1 * c1 + s2 * c2).natAbs e) .nil
        (boolT false) (ctxF F) := by
  simp only [«add_coefs/6», Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers», Result.ofExcept_ok,
    rok_bind, add_sign_ok, Erlang.erlang.«abs/1», Result.pure_eq_ok, boolT_false]
  rfl

end DecimalLaws
