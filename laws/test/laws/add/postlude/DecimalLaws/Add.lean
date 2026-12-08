module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx4
public import DecimalLaws.AddPure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

namespace DecimalLaws
open Elixir.Decimal

/-- The operand and sticky bit `add/2` passes to the context for two finite operands. -/
def addM (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) : Int × Nat × Int × Bool :=
  if c1 = 0 ∧ c2 = 0 then (addSignM s1 s2 0, 0, min e1 e2, false)
  else if c1 = 0 then ((zeroM e1 s2 c2 e2).1, (zeroM e1 s2 c2 e2).2.1, (zeroM e1 s2 c2 e2).2.2, false)
  else if c2 = 0 then ((zeroM e2 s1 c1 e1).1, (zeroM e2 s1 c1 e1).2.1, (zeroM e2 s1 c1 e1).2.2, false)
  else if e1 = e2 then
    (addSignM s1 s2 (s1 * c1 + s2 * c2), (s1 * c1 + s2 * c2).natAbs, e1, false)
  else if 36 < (adjE c1 e1 - adjE c2 e2).natAbs then
    (if adjE c2 e2 ≤ adjE c1 e1 then boundedM s1 c1 e1 s2 c2 e2 s1 s2
      else boundedM s2 c2 e2 s1 c1 e1 s1 s2)
  else
    (addSignM s1 s2 (s1 * (alignM c1 e1 c2 e2).1 + s2 * (alignM c1 e1 c2 e2).2),
      (s1 * (alignM c1 e1 c2 e2).1 + s2 * (alignM c1 e1 c2 e2).2).natAbs, min e1 e2, false)

theorem addM_comm (s1 : Int) (c1 : Nat) (e1 s2 : Int) (c2 : Nat) (e2 : Int) :
    addM s1 c1 e1 s2 c2 e2 = addM s2 c2 e2 s1 c1 e1 := by
  unfold addM
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · simp [z1, z2, addSignM_comm s1 s2, Int.min_comm]
  · simp [z1, z2]
  · simp [z1, z2]
  · simp only [z1, z2, false_and, and_false, ite_false]
    by_cases ee : e1 = e2
    · subst ee
      simp only [ite_true]
      rw [addSignM_comm s1 s2, Int.add_comm (s1 * c1)]
    · have ee' : ¬ e2 = e1 := fun h => ee h.symm
      simp only [ee, ee', ite_false]
      have gap : (adjE c1 e1 - adjE c2 e2).natAbs = (adjE c2 e2 - adjE c1 e1).natAbs := by omega
      rw [gap]
      by_cases g : 36 < (adjE c2 e2 - adjE c1 e1).natAbs
      · simp only [g, ite_true]
        by_cases o : adjE c2 e2 ≤ adjE c1 e1
        · have o' : ¬ adjE c1 e1 ≤ adjE c2 e2 := by omega
          simp only [o, o', ite_true, ite_false, boundedM, addSignM_comm s1 s2]
        · have o' : adjE c1 e1 ≤ adjE c2 e2 := by omega
          simp only [o, o', ite_true, ite_false, boundedM, addSignM_comm s1 s2]
      · simp only [g, ite_false, alignM_comm c1 e1 c2 e2 ee, Int.min_comm e1 e2, addSignM_comm s1 s2]
        rw [Int.add_comm (s2 * _)]

theorem dec_keys_coef_sign (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer s] := id rfl

theorem rand_bool (a b : Bool) :
    (Result.ok (boolT a) : Result Term).andAlso (Result.ok (boolT b)) = Result.ok (boolT (a && b)) := by
  cases a <;> cases b <;> rfl

theorem writes_ctx_get (D : Dispatcher) (body : Term → Result Term) (v : Term)
    (h : ∀ G, Writes (body (ctxF (atoms G))) v) :
    Writes (Elixir.Decimal.Context.«get/0» D >>= body) v := by
  intro env good k
  obtain ⟨G, hG⟩ := good
  rw [bind_assoc, ctx_get_bind, Result.get_continuation_apply, hG]
  exact h G env ⟨G, hG⟩ k

theorem add_writes (D D' : Dispatcher) (hD : D.inner = some D') (s1 : Int) (c1 : Nat) (e1 s2 : Int)
    (c2 : Nat) (e2 : Int) (v : Term)
    (hv : ∀ G, Writes («context/4» D' (dec (addM s1 c1 e1 s2 c2 e2).1 (addM s1 c1 e1 s2 c2 e2).2.1
      (addM s1 c1 e1 s2 c2 e2).2.2.1) .nil (boolT (addM s1 c1 e1 s2 c2 e2).2.2.2) (ctxF (atoms G))) v) :
    Writes («add/2» D (dec s1 c1 e1) (dec s2 c2 e2)) v := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«add/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_sign, Term.atom.injEq, String.reduceEq,
    imp_self, reduceCtorEq, dec_keys4, false_and, and_false]
  apply writes_ctx_get
  intro G
  simp only [Result.ofExcept_ok, cmp_eq, rand_bool, rok_bind]
  have hG := hv G
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2
    simp only [addM, and_self, ite_true] at hG
    simp only [Int.natCast_zero, decide_true, Bool.and_self, boolT_true, add_sign_ok, Result.ofExcept_ok,
      rok_bind, min_int, Result.pure_eq_ok]
    exact hG
  · subst z1
    simp only [addM, true_and, z2, ite_false, ite_true] at hG
    simp only [Int.natCast_zero, decide_true, Bool.true_and, Bool.and_true, boolT_true, boolT_false,
      show ((c2 : Int) = 0) = False from by simp [z2], decide_false, Bool.and_false, Term.atom.injEq,
      String.reduceEq, imp_self, reduceCtorEq]
    rw [add_zero_ok D' s1 e1 s2 c2 e2 z2]
    exact hG
  · subst z2
    simp only [addM, z1, false_and, ite_false, ite_true] at hG
    simp only [Int.natCast_zero, decide_true, boolT_true, boolT_false,
      show ((c1 : Int) = 0) = False from by simp [z1], decide_false, Bool.false_and, Term.atom.injEq,
      String.reduceEq, imp_self, reduceCtorEq]
    rw [add_zero_ok D' s2 e2 s1 c1 e1 z1]
    exact hG
  · have z1' : ((c1 : Int) = 0) = False := by simp [z1]
    have z2' : ((c2 : Int) = 0) = False := by simp [z2]
    simp only [z1', z2', decide_false, Bool.false_and, boolT_false, Term.atom.injEq, String.reduceEq, imp_self,
      reduceCtorEq]
    by_cases ee : e1 = e2
    · subst ee
      simp only [addM, z1, z2, and_self, ite_false, ite_true, false_and, and_false] at hG
      simp only [decide_true, boolT_true, add_coefs_ok]
      exact hG
    · simp only [addM, z1, z2, ee, and_self, ite_false, false_and, and_false] at hG
      simp only [ee, decide_false, boolT_false, add_bounded_q_ok, Result.ofExcept_ok, rok_bind]
      by_cases gap : 36 < (adjE c1 e1 - adjE c2 e2).natAbs
      · simp only [gap, ite_true] at hG
        simp only [gap, decide_true, boolT_true, ne_atoms, String.reduceEq, decide_false, Bool.not_false,
          Result.ofExcept_ok, rand_bool, Bool.and_self, Result.guard_eq, Result.tryWith_ok, add_bounded_ok D' s1 c1 e1 s2 c2 e2 z1 z2]
        exact hG
      · simp only [gap, ite_false] at hG
        simp only [gap, decide_false, boolT_false, ne_atoms, String.reduceEq, decide_true, Bool.not_true,
          Bool.not_false, Result.ofExcept_ok, rand_bool, Bool.true_and, Bool.and_false, Result.guard_eq,
          Result.tryWith_ok, add_align_ok c1 e1 c2 e2 ee, rok_bind, min_int, add_coefs_ok]
        exact hG

end DecimalLaws
