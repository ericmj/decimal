module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx5
public import DecimalLaws.DivCalc
public import DecimalLaws.DivRound

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`Decimal.div/2` on finite operands with a nonzero divisor and exponents within
3000 of zero: it reads the default context with some flags from the process
dictionary and returns `divQE`, a zero dividend through `context/2` and
otherwise the quotient `div_calc/4` computes, rounded by `context/5`.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The sign of a quotient. -/
abbrev divSign (s1 s2 : Int) : Int := if s1 = s2 then 1 else -1

theorem rofe {α : Type} (v : α) : (Result.ofExcept (.ok v) : Result α) = .ok v := id rfl

theorem rpure {α : Type} (v : α) : (pure v : Result α) = .ok v := id rfl

theorem dec_keys_coef_sign3 (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "coef", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer c, .integer s] := id rfl

theorem dec_keys_exp_sign (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "exp", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer e, .integer s] := id rfl

/-- The quotient `div/2` computes for coefficients `A` and `B ≠ 0` in the default context,
as a coefficient and an exponent. -/
def divQE (A B : Nat) (e1 e2 : Int) : Nat × Int :=
  if A = 0 then (0, e1 - e2) else
  let a := (divAdj A B).1
  let b := (divAdj A B).2.1
  let adj := (divAdj A B).2.2
  let C := a * 10 ^ 34 / b
  let E0 := e1 - e2 - (adj + 34)
  if a * 10 ^ 34 % b ≠ 0 ∨ adj + 34 < 0 then (rq C, E0 + 1 + rc C)
  else
    let c := (strip C 0).1 * 10 ^ ((strip C 0).2 - stripK C adj).toNat
    if ndig c ≤ 34 then (c, E0 + stripK C adj) else (rq c, E0 + stripK C adj + 1 + rc c)

theorem div_writes (D D' : Dispatcher) (hD : D.inner = some D') (s1 : Int) (A : Nat) (e1 s2 : Int)
    (B : Nat) (e2 : Int) (hA : A < 10 ^ 34) (hB0 : 0 < B) (hB : B < 10 ^ 34) (he1 : -3000 ≤ e1)
    (he1' : e1 ≤ 3000) (he2 : -3000 ≤ e2) (he2' : e2 ≤ 3000) :
    Writes («div/2» D (dec s1 A e1) (dec s2 B e2)) (dec (divSign s1 s2) (divQE A B e1 e2).1 (divQE A B e1 e2).2) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«div/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_sign3, dec_keys_exp_sign, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  by_cases a0 : A = 0
  · subst a0
    split
    · split
      · rename_i heq; simp at heq; omega
      split
      · rename_i heq; simp at heq; omega
      have q : divQE 0 B e1 e2 = (0, e1 - e2) := by simp [divQE]
      rw [q]
      by_cases hs : s1 = s2 <;>
        simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
          rofe, rok_bind, bind_assoc, rpure, Int.natCast_zero,
          Erlang.erlang.«-/2_integers», «context/2», «context/3»] <;>
        apply writes_ctx_get <;> intro G <;> simp only [«context/4», ctx_keys_struct] <;>
        exact ctx5_writes D' _ 0 (e1 - e2) [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩)
          (by simp [ndig]) (by omega) (by simp [ndig]; omega) G
    · rename_i h; simp at h
  · split
    · rename_i heq; simp at heq; omega
    split
    · rename_i heq; simp at heq; omega
    have a0' : ¬ (A : Int) = 0 := by omega
    obtain ⟨k1, k2, ha, hb, hadj, hba, hab, hk1, hk2⟩ := divAdj_props A B (by omega) hB0 hA hB
    have q : divQE A B e1 e2 = (let a := (divAdj A B).1
        let b := (divAdj A B).2.1
        let adj := (divAdj A B).2.2
        let C := a * 10 ^ 34 / b
        let E0 := e1 - e2 - (adj + 34)
        if a * 10 ^ 34 % b ≠ 0 ∨ adj + 34 < 0 then (rq C, E0 + 1 + rc C)
        else
          let c := (strip C 0).1 * 10 ^ ((strip C 0).2 - stripK C adj).toNat
          if ndig c ≤ 34 then (c, E0 + stripK C adj) else (rq c, E0 + stripK C adj + 1 + rc c)) := by
      simp only [divQE, a0, ite_false]
    rw [q]
    have bpos : 0 < (divAdj A B).2.1 := by rw [hb]; exact Nat.mul_pos hB0 (Nat.pos_of_ne_zero (by simp))
    by_cases hs : s1 = s2 <;>
      simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
        rofe, rok_bind, bind_assoc, rpure, a0'] <;>
      apply writes_ctx_get <;> intro G <;>
      simp only [div_adjust2_spec, ofExcept_ok_bind, ctx_keys_precision, rpure, rok_bind,
        div_calc_spec _ _ _ bpos] <;>
      generalize (divAdj A B).1 = a at * <;>
      generalize (divAdj A B).2.1 = b at * <;>
      generalize (divAdj A B).2.2 = adj at *
    all_goals
      have lo : -6068 ≤ e1 - e2 - (adj + 34) := by omega
      have hi : e1 - e2 - (adj + 34) ≤ 5999 := by omega
      have hd : e1 - e2 ≤ 6000 := by omega
      obtain ⟨hC1, hC2, nd35⟩ := quot_digits a b bpos hba hab
      rw [divCalcT]
      generalize a * 10 ^ 34 / b = C at *
      by_cases r0 : a * 10 ^ 34 % b = 0
      · by_cases neg : adj + 34 < 0
        · simp only [r0, ne_eq, not_true_eq_false, false_or, neg, ite_true, ite_false, Int.natCast_zero]
          simp only [Erlang.erlang.«-/2_integers», rofe, rok_bind, cmp_ne, decide_true, Bool.not_true]
          rw [show (Term.nil : Term) = atoms [] from rfl]
          exact ctx5_round D' _ C _ [] (Or.inl rfl) false (.integer 35)
            (Or.inr ⟨rfl, nd35.symm⟩) (by omega) (by omega) G
        · obtain ⟨k0, hk0, hk0e, -, spos⟩ := strip_spec C 0 (by omega)
          have hK : stripK C adj = min (strip C 0).2 (adj + 34) := rfl
          generalize stripK C adj = K at *
          generalize (strip C 0).1 = st at *
          generalize (strip C 0).2 = z at *
          subst hk0e
          have K0 : 0 ≤ K := by omega
          have Kk : K ≤ k0 := by omega
          obtain ⟨j, hj⟩ : ∃ j : Nat, (0 + (k0 : Int) - K).toNat = j := ⟨_, rfl⟩
          have hcK : st * 10 ^ j * 10 ^ K.toNat = C := by
            rw [Nat.mul_assoc, ← Nat.pow_add, show j + K.toNat = k0 by omega, hk0]
          have cle : st * 10 ^ j ≤ C := by
            rw [← hcK]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by simp))
          have cast : ((st : Int) * 10 ^ j) = ((st * 10 ^ j : Nat) : Int) := by simp
          have he : e1 - e2 - (adj + 34 - K) = e1 - e2 - (adj + 34) + K := by omega
          simp only [r0, ne_eq, not_true_eq_false, false_or, neg, ite_true, ite_false, hj, cast]
          simp only [Erlang.erlang.«-/2_integers», rofe, rok_bind, cmp_ne, decide_true, Bool.not_true, he]
          rw [show (Term.nil : Term) = atoms [] from rfl]
          by_cases fits : ndig (st * 10 ^ j) ≤ 34
          · simp only [fits, ite_true]
            exact ctx5_writes D' _ _ _ [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩) fits
              (by omega) (by omega) G
          · simp only [fits, ite_false]
            have n35 : ndig (st * 10 ^ j) = 35 := by
              have := ndig_le_of_lt (st * 10 ^ j) 35 (by omega) (by omega)
              omega
            exact ctx5_round D' _ _ _ [] (Or.inl rfl) false (.atom "nil") (Or.inl ⟨rfl, n35.symm⟩)
              (by omega) (by omega) G
      · simp only [r0, ne_eq, not_false_eq_true, true_or, ite_true]
        simp only [Erlang.erlang.«-/2_integers», rofe, rok_bind, cmp_ne,
          decide_eq_false (by exact_mod_cast r0 : ¬ ((a * 10 ^ 34 % b : Nat) : Int) = 0), Bool.not_false]
        exact ctx5_round D' _ C _ ["inexact", "rounded"] (Or.inr rfl) true (.integer 35)
          (Or.inr ⟨rfl, nd35.symm⟩) (by omega) (by omega) G

end DecimalLaws
