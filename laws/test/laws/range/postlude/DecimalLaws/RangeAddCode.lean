module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.RangeAddPure
public import DecimalLaws.Ctx5

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`add/2` of two finite decimals under a context with any precision `P` and
rounding mode passes `context/4` the operand and sticky bit `addMP`, and leaves
what `context/4` leaves (`add_reach`).
-/

namespace DecimalLaws
open Elixir.Decimal

/-- The operand and sticky bit `add/2` passes to the context for two finite operands. -/
def addMP (P : Nat) (m : Mode) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    Int × Nat × Int × Bool :=
  if c1 = 0 ∧ c2 = 0 then (addSignP m s1 s2 0, 0, min e1 e2, false)
  else if c1 = 0 then ((zeroP P e1 s2 c2 e2).1, (zeroP P e1 s2 c2 e2).2.1, (zeroP P e1 s2 c2 e2).2.2, false)
  else if c2 = 0 then ((zeroP P e2 s1 c1 e1).1, (zeroP P e2 s1 c1 e1).2.1, (zeroP P e2 s1 c1 e1).2.2, false)
  else if e1 = e2 then
    (addSignP m s1 s2 (s1 * c1 + s2 * c2), (s1 * c1 + s2 * c2).natAbs, e1, false)
  else if (P : Int) + 2 < ((adjP c1 e1 - adjP c2 e2).natAbs : Int) then
    (if adjP c2 e2 ≤ adjP c1 e1 then boundedP P m s1 c1 e1 s2 c2 e2 s1 s2
      else boundedP P m s2 c2 e2 s1 c1 e1 s1 s2)
  else
    (addSignP m s1 s2 (s1 * (alignP c1 e1 c2 e2).1 + s2 * (alignP c1 e1 c2 e2).2),
      (s1 * (alignP c1 e1 c2 e2).1 + s2 * (alignP c1 e1 c2 e2).2).natAbs, min e1 e2, false)

theorem dec_keys_coef_signP (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer s] := id rfl

theorem add_reach (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)} {P : Nat} {m : Mode}
    {F : Term} (h : CtxOk E P m F) (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) (v : Term)
    (env : Environment) (henv : ctxVal env = .map E) (Q : Environment → Prop)
    (hv : ∃ env', Reach env («context/4» D' (dec (addMP P m s1 c1 e1 s2 c2 e2).1
      (addMP P m s1 c1 e1 s2 c2 e2).2.1 (addMP P m s1 c1 e1 s2 c2 e2).2.2.1) .nil
      (boolT (addMP P m s1 c1 e1 s2 c2 e2).2.2.2) (.map E)) v env' ∧ Q env') :
    ∃ env', Reach env («add/2» D (dec s1 c1 e1) (dec s2 c2 e2)) v env' ∧ Q env' := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«add/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_signP, Term.atom.injEq, String.reduceEq,
    imp_self, reduceCtorEq, dec_keys4, false_and, and_false]
  rw [ctx_get_bind]
  obtain ⟨env', hr, hq⟩ := hv
  refine ⟨env', Reach.get ?_, hq⟩
  rw [henv]
  simp only [Result.ofExcept_ok, cmp_eq, rand_bool, rok_bind]
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2
    simp only [addMP, and_self, ite_true] at hr
    simp only [Int.natCast_zero, decide_true, Bool.and_self, boolT_true, add_sign_any h, Result.ofExcept_ok,
      rok_bind, min_int, Result.pure_eq_ok]
    exact hr
  · subst z1
    simp only [addMP, true_and, z2, ite_false, ite_true] at hr
    simp only [Int.natCast_zero, decide_true, Bool.true_and, Bool.and_true, boolT_true, boolT_false,
      show ((c2 : Int) = 0) = False from by simp [z2], decide_false, Bool.and_false, Term.atom.injEq,
      String.reduceEq, imp_self, reduceCtorEq]
    rw [add_zero_any _ h s1 e1 s2 c2 e2 z2]
    exact hr
  · subst z2
    simp only [addMP, z1, false_and, ite_false, ite_true] at hr
    simp only [Int.natCast_zero, decide_true, boolT_true, boolT_false,
      show ((c1 : Int) = 0) = False from by simp [z1], decide_false, Bool.false_and, Term.atom.injEq,
      String.reduceEq, imp_self, reduceCtorEq]
    rw [add_zero_any _ h s2 e2 s1 c1 e1 z1]
    exact hr
  · have z1' : ((c1 : Int) = 0) = False := by simp [z1]
    have z2' : ((c2 : Int) = 0) = False := by simp [z2]
    simp only [z1', z2', decide_false, Bool.false_and, boolT_false, Term.atom.injEq, String.reduceEq, imp_self,
      reduceCtorEq]
    by_cases ee : e1 = e2
    · subst ee
      simp only [addMP, z1, z2, and_self, ite_false, ite_true, false_and, and_false] at hr
      simp only [decide_true, boolT_true, add_coefs_any _ h]
      exact hr
    · simp only [addMP, z1, z2, ee, and_self, ite_false, false_and, and_false] at hr
      simp only [ee, decide_false, boolT_false, add_bounded_q_any h, Result.ofExcept_ok, rok_bind]
      by_cases gap : (P : Int) + 2 < ((adjP c1 e1 - adjP c2 e2).natAbs : Int)
      · simp only [gap, ite_true] at hr
        simp only [gap, decide_true, boolT_true, ne_atoms, String.reduceEq, decide_false, Bool.not_false,
          Result.ofExcept_ok, rand_bool, Bool.and_self, Result.guard_eq, Result.tryWith_ok,
          add_bounded_any _ h s1 c1 e1 s2 c2 e2 z1 z2]
        exact hr
      · simp only [gap, ite_false] at hr
        simp only [gap, decide_false, boolT_false, ne_atoms, String.reduceEq, decide_true, Bool.not_true,
          Bool.not_false, Result.ofExcept_ok, rand_bool, Bool.true_and, Bool.and_false, Result.guard_eq,
          Result.tryWith_ok, add_align_okP c1 e1 c2 e2 ee, rok_bind, min_int, add_coefs_any _ h]
        exact hr

end DecimalLaws
