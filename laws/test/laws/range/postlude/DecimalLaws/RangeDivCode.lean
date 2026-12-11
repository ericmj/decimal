module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.RangeAddCode
public import DecimalLaws.RangeIntDiv

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`div_int/2`, `rem/2` and `div_rem/2` on finite operands with a nonzero divisor
whose integer quotient `N / D` is below `10 ^ P`, in a context of precision
`P`. Each reads the context once and divides with `integer_division/6`
(`intdivP`). `div_int/2` passes the quotient, with exponent 0, to `context/4`
(`div_int_reach`). `rem/2` passes it the remainder `N - D * (N / D)` at the
smaller exponent of the operands (`rem_reach`). `div_rem/2` passes a zero
quotient to `context/4` and then the remainder; a nonzero quotient goes through
the exponent limits, whose signals `context/4` records with the remainder's
(`div_rem_reach`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The sign of a quotient. -/
abbrev qSignP (s1 s2 : Int) : Int := if s1 = s2 then 1 else -1

/-- The integer quotient of the operands aligned at the smaller exponent. -/
def quotP (A B : Nat) (e1 e2 : Int) : Nat :=
  A * 10 ^ (e1 - min e1 e2).toNat / (B * 10 ^ (e2 - min e1 e2).toNat)

/-- The remainder of the operands aligned at the smaller exponent. -/
def remP (A B : Nat) (e1 e2 : Int) : Nat :=
  A * 10 ^ (e1 - min e1 e2).toNat - B * 10 ^ (e2 - min e1 e2).toNat * quotP A B e1 e2

theorem dec_keys_exp_signP (s c e : Int) :
    Term.getMapKeys [.atom "__struct__", .atom "exp", .atom "sign"] (dec s c e) =
      [.atom "Elixir.Decimal", .integer e, .integer s] := id rfl

theorem dec_keys_coef_aloneP (s c e : Int) : Term.getMapKeys [.atom "coef"] (dec s c e) = [.integer c] := id rfl

theorem update_coef_decP (s c e c' : Int) :
    Erlang.maps.«update/3» (.atom "coef") (.integer c') (dec s c e) = .ok (dec s c' e) := id rfl

theorem add_align_specP (c1 e1 c2 e2 : Int) :
    «add_align/4» (.integer c1) (.integer e1) (.integer c2) (.integer e2) =
      .ok (.tuple #[.integer (c1 * 10 ^ (e1 - min e1 e2).toNat), .integer (c2 * 10 ^ (e2 - min e1 e2).toNat)]) := by
  unfold «add_align/4»
  simp only [cmp_eq, cmp_gt, cmp_lt, guard_boolP]
  by_cases ee : e1 = e2
  · subst ee; simp
  · rw [decide_eq_false ee]
    by_cases gt : e2 < e1
    · obtain ⟨j, hj⟩ : ∃ j : Nat, e1 - e2 = j := ⟨(e1 - e2).toNat, by omega⟩
      simp [gt, Erlang.erlang.«-/2_integers», hj, pow10_nat, show min e1 e2 = e2 by omega,
        show e1 - e2 = (j : Int) from hj]
    · have lt : e1 < e2 := by omega
      obtain ⟨j, hj⟩ : ∃ j : Nat, e2 - e1 = j := ⟨(e2 - e1).toNat, by omega⟩
      simp [gt, lt, Erlang.erlang.«-/2_integers», hj, pow10_nat, show min e1 e2 = e1 by omega]

theorem exact_rem_specP (d : Dispatcher) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 s Q : Int) (S F : Term) :
    «exact_rem/5» d (dec s1 A e1) (dec s2 B e2) (dec s Q 0) S F =
      «context/4» d (dec s1 ((A : Int) * 10 ^ (e1 - min e1 e2).toNat - B * Q * 10 ^ (e2 - min e1 e2).toNat)
        (min e1 e2)) S (.atom "false") F := by
  rw [«exact_rem/5»]
  simp only [dec_keys_struct, dec_keys_coef, dec_keys4, dec_keys3, Erlang.erlang.«*/2_integers»,
    Result.ofExcept_ok, rok_bind, add_align_specP, Erlang.erlang.«-/2_integers», min_int, Result.pure_eq_ok]

theorem zero_quotient_rem_specP (d : Dispatcher) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int)
    (F : Term) :
    «zero_quotient_rem/3» d (dec s1 A e1) (dec s2 B e2) F =
      «context/4» d (dec s1 ((A : Int) * 10 ^ (e1 - min e1 e2).toNat) (min e1 e2)) .nil (.atom "false") F := by
  unfold «zero_quotient_rem/3»
  simp only [dec_keys3, dec_keys_struct_exp, cmp_gt, Result.ofExcept_ok, Result.guard_eq, Result.tryWith_ok]
  by_cases gt : e2 < e1
  · obtain ⟨j, hj⟩ : ∃ j : Nat, e1 - e2 = j := ⟨(e1 - e2).toNat, by omega⟩
    rw [decide_eq_true gt, boolT_true, show min e1 e2 = e2 by omega, hj]
    simp only [cmp_eq, Result.ofExcept_ok, rok_bind, Erlang.erlang.«-/2_integers», hj, pow10_nat,
      Erlang.erlang.«*/2_integers», Int.toNat_natCast, is_map_dec, Result.guard_eq, Result.tryWith_ok, Term.true]
    by_cases a0 : (A : Int) = 0
    · simp only [a0, decide_true, boolT_true, Result.pure_eq_ok, rok_bind, update_coef_decP, update_exp_dec,
        Result.ofExcept_ok, Int.zero_mul]
    · simp only [a0, decide_false, boolT_false, rok_bind, update_coef_decP, update_exp_dec, Result.ofExcept_ok]
  · rw [decide_eq_false gt, boolT_false, show min e1 e2 = e1 by omega]
    simp

/-- The remainder is below the divisor, so it is the aligned dividend less the
divisor times the quotient, as an integer. -/
theorem rem_castP (A B : Nat) (e1 e2 : Int) :
    (A : Int) * 10 ^ (e1 - min e1 e2).toNat - B * (quotP A B e1 e2 : Int) * 10 ^ (e2 - min e1 e2).toNat =
      (remP A B e1 e2 : Int) := by
  unfold remP
  have hfl : B * 10 ^ (e2 - min e1 e2).toNat * quotP A B e1 e2 ≤ A * 10 ^ (e1 - min e1 e2).toNat :=
    Nat.mul_div_le _ _
  rw [Int.natCast_sub hfl]; push_cast; grind

theorem div_int_reach (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)} {P : Nat} {m : Mode}
    (h : AddCtx E P m) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (hB0 : 0 < B)
    (fits : quotP A B e1 e2 < 10 ^ P) (v : Term) (env : Environment) (henv : ctxVal env = .map E)
    (Q : Environment → Prop)
    (hv : ∃ env', Reach env («context/4» D' (dec (qSignP s1 s2) (quotP A B e1 e2 : Int) 0) .nil (.atom "false")
      (.map E)) v env' ∧ Q env') :
    ∃ env', Reach env («div_int/2» D (dec s1 A e1) (dec s2 B e2)) v env' ∧ Q env' := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«div_int/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_signP, dec_keys_exp_signP, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  have ID := intdivP (qSignP s1 s2) A e1 B e2 P _ _ hB0 (by omega) (by omega) fits
  obtain ⟨env', hr, hq⟩ := hv
  refine ⟨env', ?_, hq⟩
  unfold quotP at hr
  generalize A * 10 ^ (e1 - min e1 e2).toNat / (B * 10 ^ (e2 - min e1 e2).toNat) = Qn at ID hr
  split
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    by_cases hs : s1 = s2 <;>
      simp only [hs, qSignP, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false, Result.ofExcept_ok,
        rok_bind, bind_assoc, Result.pure_eq_ok] at ID hr ⊢ <;>
      rw [ctx_get_bind] <;> refine Reach.get ?_ <;> rw [henv] <;>
      simp only [h.prec, Result.pure_eq_ok, rok_bind, ID, Result.ofExcept_ok] <;>
      by_cases z : Qn = 0 <;> simp only [z, ↓reduceIte, rok_bind, Result.pure_eq_ok] at hr ⊢ <;> exact hr

theorem rem_reach (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)} {P : Nat} {m : Mode}
    (h : AddCtx E P m) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (hB0 : 0 < B)
    (fits : quotP A B e1 e2 < 10 ^ P) (v : Term) (env : Environment) (henv : ctxVal env = .map E)
    (Q : Environment → Prop)
    (hv : ∃ env', Reach env («context/4» D' (dec s1 (remP A B e1 e2 : Int) (min e1 e2)) .nil (.atom "false")
      (.map E)) v env' ∧ Q env') :
    ∃ env', Reach env («rem/2» D (dec s1 A e1) (dec s2 B e2)) v env' ∧ Q env' := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«rem/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_signP, dec_keys_exp_signP, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  have ID := intdivP (qSignP s1 s2) A e1 B e2 P _ _ hB0 (by omega) (by omega) fits
  obtain ⟨env', hr, hq⟩ := hv
  refine ⟨env', ?_, hq⟩
  rw [← rem_castP] at hr
  unfold quotP at hr
  generalize A * 10 ^ (e1 - min e1 e2).toNat / (B * 10 ^ (e2 - min e1 e2).toNat) = Qn at ID hr
  split
  all_goals (try (rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    by_cases hs : s1 = s2 <;>
      simp only [hs, qSignP, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false, Result.ofExcept_ok,
        rok_bind, bind_assoc, Result.pure_eq_ok] at ID hr ⊢ <;>
      rw [ctx_get_bind] <;> refine Reach.get ?_ <;> rw [henv] <;>
      simp only [h.prec, Result.pure_eq_ok, rok_bind, ID, Result.ofExcept_ok] <;>
      by_cases z : Qn = 0 <;>
      simp only [z, ↓reduceIte, rok_bind, Result.pure_eq_ok, exact_rem_specP, zero_quotient_rem_specP,
        Int.natCast_zero, Int.mul_zero, Int.zero_mul, Int.sub_zero] at hr ⊢ <;> exact hr

theorem div_rem_reach_zero (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)} {P : Nat}
    {m : Mode} (h : AddCtx E P m) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (hB0 : 0 < B)
    (fits : quotP A B e1 e2 < 10 ^ P) (z : quotP A B e1 e2 = 0) (a b : Term) (env env1 env2 : Environment)
    (henv : ctxVal env = .map E)
    (ha : Reach env («context/4» D' (dec (qSignP s1 s2) 0 0) .nil (.atom "false") (.map E)) a env1)
    (hb : Reach env1 («context/4» D' (dec s1 (remP A B e1 e2 : Int) (min e1 e2)) .nil (.atom "false") (.map E))
      b env2) :
    Reach env («div_rem/2» D (dec s1 A e1) (dec s2 B e2)) (.tuple #[a, b]) env2 := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«div_rem/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_signP, dec_keys_exp_signP, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  have ID := intdivP (qSignP s1 s2) A e1 B e2 P _ _ hB0 (by omega) (by omega) fits
  rw [← rem_castP] at hb
  unfold quotP at hb z
  rw [z] at ID hb
  split
  all_goals (try (rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    by_cases hs : s1 = s2 <;>
      simp only [hs, qSignP, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false, Result.ofExcept_ok,
        rok_bind, bind_assoc, Result.pure_eq_ok] at ID ha hb ⊢ <;>
      rw [ctx_get_bind] <;> refine Reach.get ?_ <;> rw [henv] <;>
      simp only [h.prec, Result.pure_eq_ok, rok_bind, ID, Result.ofExcept_ok, ↓reduceIte, bind_assoc,
        zero_quotient_rem_specP, Int.natCast_zero, Int.mul_zero, Int.zero_mul, Int.sub_zero] at hb ⊢ <;>
      exact Reach.bind ha (Reach.bind hb (Reach.ok _ _))

theorem div_rem_reach_pos (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)} {P : Nat}
    {m : Mode} (h : AddCtx E P m) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (hB0 : 0 < B)
    (fits : quotP A B e1 e2 < 10 ^ P) (z : quotP A B e1 e2 ≠ 0) (V : Term) (ES : List String) (b : Term)
    (env env2 : Environment) (henv : ctxVal env = .map E)
    (hx : «exponent_limits/5» (dec (qSignP s1 s2) (quotP A B e1 e2 : Int) 0) (.integer (ndig (quotP A B e1 e2)))
      (.map E) (dec (qSignP s1 s2) (quotP A B e1 e2 : Int) 0) (.atom "false") = .ok (.tuple #[V, atoms ES]))
    (hb : Reach env («context/4» D' (dec s1 (remP A B e1 e2 : Int) (min e1 e2)) (atoms ES) (.atom "false")
      (.map E)) b env2) :
    Reach env («div_rem/2» D (dec s1 A e1) (dec s2 B e2)) (.tuple #[V, b]) env2 := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«div_rem/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_signP, dec_keys_exp_signP, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  have ID := intdivP (qSignP s1 s2) A e1 B e2 P _ _ hB0 (by omega) (by omega) fits
  rw [← rem_castP] at hb
  unfold quotP at hb z hx
  generalize A * 10 ^ (e1 - min e1 e2).toNat / (B * 10 ^ (e2 - min e1 e2).toNat) = Qn at ID hb z hx
  split
  all_goals (try (rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    by_cases hs : s1 = s2 <;>
      simp only [hs, qSignP, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false, Result.ofExcept_ok,
        rok_bind, bind_assoc, Result.pure_eq_ok] at ID hx hb ⊢ <;>
      rw [ctx_get_bind] <;> refine Reach.get ?_ <;> rw [henv] <;>
      simp only [h.prec, Result.pure_eq_ok, rok_bind, ID, Result.ofExcept_ok, z, ↓reduceIte, bind_assoc,
        dec_keys_coef_aloneP, coef_length_nat, hx, exact_rem_specP] <;>
      exact Reach.bind hb (Reach.ok _ _)

end DecimalLaws
