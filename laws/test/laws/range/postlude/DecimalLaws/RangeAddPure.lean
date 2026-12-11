module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Pure
public import DecimalLaws.AnyCtx

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The helpers of `add/2` as arithmetic under a context with any precision `P`
and rounding mode: the sign of a sum, the scaling of an operand to a working
exponent with a sticky bit for the digits it drops, and the operands
`add_bounded/3`, `add_zero/3` and `add_coefs/6` pass to `context/4`.
-/

namespace DecimalLaws
open Elixir.Decimal

/-- The entries of a context `add/2` reads: precision `P` and rounding mode `m`. -/
structure AddCtx (E : List (Term × Term)) (P : Nat) (m : Mode) : Prop where
  prec : Term.getMapKeys [.atom "precision"] (.map E) = [.integer P]
  round : Term.getMapKeys [.atom "rounding"] (.map E) = [.atom m.name]

/-- The sign `add_sign/4` gives a sum under rounding mode `m`. -/
def addSignP (m : Mode) (s1 s2 x : Int) : Int :=
  if 0 < x then 1 else if x < 0 then -1 else if s1 = -1 ∧ s2 = -1 then -1
  else if s1 ≠ s2 ∧ m = .floor then -1 else 1

theorem addSignP_nonzero (m : Mode) (s1 s2 x : Int) (h : x ≠ 0) : addSignP m s1 s2 x = sgn x := by
  unfold addSignP sgn
  by_cases p : 0 < x
  · simp [p]; omega
  · have n : x < 0 := by omega
    simp [p, n]

theorem mode_name_floor (m : Mode) : (m.name = "floor") = (m = .floor) := by
  cases m <;> simp [Mode.name]

theorem add_sign_any {E : List (Term × Term)} {P : Nat} {m : Mode} (h : AddCtx E P m)
    (s1 s2 x : Int) :
    «add_sign/4» (.integer s1) (.integer s2) (.integer x) (.map E) = .ok (.integer (addSignP m s1 s2 x)) := by
  rw [«add_sign/4»]
  simp only [cmp_gt, cmp_lt, cmp_eq, cmp_ne, Lynx.Except.ok_bind, andAlso_bool, h.round,
    Lynx.Except.pure_eq_ok, eq_atoms, mode_name_floor]
  unfold addSignP
  by_cases h1 : 0 < x
  · simp [h1]
  by_cases h2 : x < 0
  · simp [h1, h2]
  by_cases h3 : s1 = -1 ∧ s2 = -1
  · simp [h1, h2, h3]
  · have : (decide (s1 = -1) && decide (s2 = -1)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [h1, h2, h3, decide_false, boolT_false, ite_false, this]
    by_cases h4 : s1 ≠ s2 ∧ m = .floor
    · have : (!decide (s1 = s2) && decide (m = .floor)) = true := by simp; omega
      simp [this, h4]
    · have : (!decide (s1 = s2) && decide (m = .floor)) = false := by
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]
        by_cases q : s1 = s2
        · exact Or.inl q
        · exact Or.inr (fun hm => h4 ⟨q, hm⟩)
      simp [this, h4]

def scaleP (c : Nat) (e base : Int) : Nat × Bool :=
  if base ≤ e then (c * 10 ^ (e - base).toNat, false)
  else if ndig c ≤ (base - e).toNat then (0, true)
  else (c / 10 ^ (base - e).toNat, decide (c % 10 ^ (base - e).toNat ≠ 0))

theorem scale_okP (c : Nat) (c0 : c ≠ 0) (e base : Int) :
    «add_scale_to_base/3» (.integer c) (.integer e) (.integer base) =
      .ok (.tuple #[.integer (scaleP c e base).1, boolT (scaleP c e base).2]) := by
  rw [«add_scale_to_base/3».eq_def]
  split
  · rename_i h; simp at h; omega
  · simp only [Lynx.Except.guard_ok, cmp_ge]
    unfold scaleP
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

def intSignP (x : Int) : Int := if 0 < x then 1 else if x < 0 then -1 else 0

theorem integer_sign_okP (x : Int) : «integer_sign/1» (.integer x) = .ok (.integer (intSignP x)) := by
  unfold intSignP
  simp only [«integer_sign/1», Lynx.Except.guard_ok, cmp_gt, cmp_lt]
  by_cases h1 : 0 < x
  · simp [h1]
  by_cases h2 : x < 0
  · simp [h1, h2]
  · simp [h1, h2]

def stickyP (sum tail : Int) (st : Bool) : Int × Bool :=
  if st then
    (if intSignP sum = 0 then tail else if intSignP sum = tail then sum else sum - intSignP sum, true)
  else (sum, false)

theorem add_sticky_okP (sum tail : Int) (st : Bool) :
    «add_sticky/3» (.integer sum) (.integer tail) (boolT st) =
      .ok (.tuple #[.integer (stickyP sum tail st).1, boolT (stickyP sum tail st).2]) := by
  cases st
  · simp [«add_sticky/3», stickyP, boolT]
  · simp only [«add_sticky/3», boolT_true, integer_sign_okP, Lynx.Except.ok_bind, cmp_eq, stickyP, ite_true]
    by_cases h1 : intSignP sum = 0
    · simp [h1]
    by_cases h2 : intSignP sum = tail
    · subst h2; simp [h1]
    · simp [h1, h2]

def alignP (c1 : Nat) (e1 : Int) (c2 : Nat) (e2 : Int) : Nat × Nat :=
  if e2 < e1 then (c1 * 10 ^ (e1 - e2).toNat, c2) else (c1, c2 * 10 ^ (e2 - e1).toNat)

theorem add_align_okP (c1 : Nat) (e1 : Int) (c2 : Nat) (e2 : Int) (ne : e1 ≠ e2) :
    «add_align/4» (.integer c1) (.integer e1) (.integer c2) (.integer e2) =
      .ok (.tuple #[.integer (alignP c1 e1 c2 e2).1, .integer (alignP c1 e1 c2 e2).2]) := by
  simp only [«add_align/4», Lynx.Except.guard_ok, cmp_eq, cmp_gt, cmp_lt, ne, decide_false, boolT_false,
    Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq]
  unfold alignP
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

def adjP (c : Nat) (e : Int) : Int := e + ndig c - 1

theorem add_bounded_q_any {E : List (Term × Term)} {P : Nat} {m : Mode} (h : AddCtx E P m)
    (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    «add_bounded?/3» (dec s1 c1 e1) (dec s2 c2 e2) (.map E) =
      .ok (boolT (decide ((P : Int) + 2 < (adjP c1 e1 - adjP c2 e2).natAbs))) := by
  simp only [«add_bounded?/3», dec_keys_struct, dec_keys3, coef_length_nat, Lynx.Except.ok_bind,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», h.prec, Lynx.Except.pure_eq_ok,
    cmp_gt]
  simp only [Erlang.erlang.«abs/1», adjP, Lynx.Except.ok_bind, cmp_gt]
  congr 3

theorem add_bounded_order_okP (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (h1 : c1 ≠ 0)
    (h2 : c2 ≠ 0) :
    «add_bounded_order/2» (dec s1 c1 e1) (dec s2 c2 e2) =
      .ok (if adjP c2 e2 ≤ adjP c1 e1 then .tuple #[dec s1 c1 e1, dec s2 c2 e2]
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
  unfold adjP
  by_cases h : e2 + (ndig c2 : Int) - 1 ≤ e1 + ndig c1 - 1
  · simp [h]
  · simp [h]

/-- The operands `add_bounded/3` passes to the context, from the operand with
the larger adjusted exponent and the other one. -/
def boundedP (P : Nat) (m : Mode) (hs : Int) (hc : Nat) (he : Int) (ls : Int) (lc : Nat) (le : Int)
    (s1 s2 : Int) : Int × Nat × Int × Bool :=
  let base := min he (adjP hc he - (P + 2) + 1)
  let H := (scaleP hc he base).1
  let L := scaleP lc le base
  let st := stickyP (hs * H + ls * L.1) ls L.2
  (addSignP m s1 s2 st.1, st.1.natAbs, base, st.2)

theorem dec_keys_coef1P (s c e : Int) : Term.getMapKeys [.atom "coef"] (dec s c e) = [.integer c] := id rfl
theorem dec_keys_sign1P (s c e : Int) : Term.getMapKeys [.atom "sign"] (dec s c e) = [.integer s] := id rfl

theorem scaleP_high (c : Nat) (e base : Int) (h : base ≤ e) : (scaleP c e base).2 = false := by
  simp [scaleP, h]

theorem add_bounded_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode}
    (h : AddCtx E P m) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) :
    «add_bounded/3» D (dec s1 c1 e1) (dec s2 c2 e2) (.map E) =
      (let r := if adjP c2 e2 ≤ adjP c1 e1 then boundedP P m s1 c1 e1 s2 c2 e2 s1 s2
        else boundedP P m s2 c2 e2 s1 c1 e1 s1 s2
       «context/4» D (dec r.1 r.2.1 r.2.2.1) .nil (boolT r.2.2.2) (.map E)) := by
  simp only [«add_bounded/3», dec_keys_struct, add_bounded_order_okP s1 c1 e1 s2 c2 e2 h1 h2]
  have hm1 : ∀ x, (scaleP c1 e1 (min e1 x)).2 = false := fun x => scaleP_high _ _ _ (Int.min_le_left _ _)
  have hm2 : ∀ x, (scaleP c2 e2 (min e2 x)).2 = false := fun x => scaleP_high _ _ _ (Int.min_le_left _ _)
  by_cases o : adjP c2 e2 ≤ adjP c1 e1
  all_goals
    simp only [o, ite_true, ite_false, Result.ofExcept_ok, rok_bind, h.prec, Result.pure_eq_ok,
      Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«*/2_integers», dec_keys_exp,
      dec_keys3, dec_keys_coef1P, dec_keys_sign1P, coef_length_nat, min_int, scale_okP c1 h1, scale_okP c2 h2,
      hm1, hm2, boolT_false, add_sticky_okP, add_sign_any h, Erlang.erlang.«abs/1»]
    simp only [boundedP, adjP, dec]

/-- The operand `add_zero/3` passes to the context for a zero with exponent `ze`. -/
def zeroP (P : Nat) (ze s : Int) (c : Nat) (e : Int) : Int × Nat × Int :=
  if e ≤ ze then (s, c, e)
  else if (P : Int) + 2 < e - ze then
    (s, (scaleP c e (min e (adjP c e - (P + 2) + 1))).1, min e (adjP c e - (P + 2) + 1))
  else (s, c * 10 ^ (e - ze).toNat, ze)

theorem add_zero_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode}
    (h : AddCtx E P m) (zs ze s : Int) (c : Nat) (e : Int) (hc : c ≠ 0) :
    «add_zero/3» D (dec zs 0 ze) (dec s c e) (.map E) =
      (let r := zeroP P ze s c e
       «context/4» D (dec r.1 r.2.1 r.2.2) .nil (boolT false) (.map E)) := by
  have hm : ∀ x, (scaleP c e (min e x)).2 = false := fun x => scaleP_high _ _ _ (Int.min_le_left _ _)
  simp only [«add_zero/3», dec_keys3, dec_keys_struct, dec_keys4, Result.ofExcept_ok, rok_bind, cmp_ge]
  unfold zeroP
  by_cases z1 : e ≤ ze
  · simp [z1]
  · simp only [z1, decide_false, boolT_false, ite_false, Erlang.erlang.«-/2_integers», Result.ofExcept_ok,
      rok_bind, h.prec, Result.pure_eq_ok, Erlang.erlang.«+/2_integers», cmp_gt]
    by_cases z2 : (P : Int) + 2 < e - ze
    · simp only [z2, decide_true, boolT_true, ite_true]
      simp only [«add_bounded_zero/2», dec_keys_struct, h.prec, Result.pure_eq_ok, rok_bind,
        Result.ofExcept_ok, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», dec_keys_exp,
        dec_keys3, coef_length_nat, min_int, dec_keys_coef1P, scale_okP c hc, hm, boolT_false, dec_keys_sign1P]
      simp only [adjP, dec]
    · simp only [z2, decide_false, boolT_false, ite_false]
      rw [pow10_int _ (by omega)]
      simp only [Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers», Result.pure_eq_ok]
      simp only [dec]
      push_cast
      rfl

theorem add_coefs_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode}
    (h : AddCtx E P m) (s1 c1 s2 c2 e : Int) :
    «add_coefs/6» D (.integer s1) (.integer c1) (.integer s2) (.integer c2) (.integer e) (.map E) =
      «context/4» D (dec (addSignP m s1 s2 (s1 * c1 + s2 * c2)) (s1 * c1 + s2 * c2).natAbs e) .nil
        (boolT false) (.map E) := by
  simp only [«add_coefs/6», Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers», Result.ofExcept_ok,
    rok_bind, add_sign_any h, Erlang.erlang.«abs/1», Result.pure_eq_ok, boolT_false]

end DecimalLaws
