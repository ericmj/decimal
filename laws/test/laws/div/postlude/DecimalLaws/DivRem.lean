module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx5
public import DecimalLaws.DivRun
public import DecimalLaws.DivInt

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`Decimal.div_rem/2` on representable operands whose integer quotient has at
most 34 digits. With both aligned at the smaller exponent, as `N` and `D`, the
quotient is `N / D` and the remainder `N - D * (N / D)` at that exponent, which
`context/4` returns as is; a zero quotient keeps its exponent within the
context's limits and leaves the dividend, which `context/4` returns as is, as
the remainder.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem add_align_spec (c1 e1 c2 e2 : Int) :
    «add_align/4» (.integer c1) (.integer e1) (.integer c2) (.integer e2) =
      .ok (.tuple #[.integer (c1 * 10 ^ (e1 - min e1 e2).toNat), .integer (c2 * 10 ^ (e2 - min e1 e2).toNat)]) := by
  unfold «add_align/4»
  simp only [cmp_eq, cmp_gt, cmp_lt, guard_bool]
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

theorem exact_rem_gen (d : Dispatcher) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 s Q : Int) (F : Term) :
    «exact_rem/4» d (dec s1 A e1) (dec s2 B e2) (dec s Q 0) F =
      «context/4» d (dec s1 ((A : Int) * 10 ^ (e1 - min e1 e2).toNat - B * Q * 10 ^ (e2 - min e1 e2).toNat)
        (min e1 e2)) .nil (.atom "false") F := by
  rw [«exact_rem/4»]
  simp only [dec_keys_struct, dec_keys_coef, dec_keys4, dec_keys3, Erlang.erlang.«*/2_integers», rofe, rok_bind,
    add_align_spec, Erlang.erlang.«-/2_integers», min_int, rpure]

/-- The exponent the context gives a zero: clamped from etiny to emax. -/
def clampE (e : Int) : Int := if 6144 < e then 6144 else if e < -6176 then -6176 else e

theorem exponent_limits_zero_clamp (s e : Int) (dg F u b : Term) :
    ∃ ES, okSigs ES ∧
      «exponent_limits/5» (dec s 0 e) dg (ctxF F) u b = .ok (.tuple #[dec s 0 (clampE e), atoms ES]) := by
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  simp only [ctx_keys_emax_emin, ne_int_atom, Term.true, Lynx.Except.andAlso_true,
    cmp_gt, cmp_lt, etiny_ctx, Lynx.Except.ok_bind, is_map_dec, Lynx.Except.guard_ok, update_exp_dec,
    Lynx.Except.pure_eq_ok]
  unfold clampE
  by_cases hi : (6144 : Int) < e
  · rw [decide_eq_true hi]
    exact ⟨["clamped"], by simp [okSigs, okSig], by simp [hi, boolT, atoms]⟩
  · rw [decide_eq_false hi]
    by_cases lo : e < (-6176 : Int)
    · rw [decide_eq_true lo]
      exact ⟨["clamped"], by simp [okSigs, okSig], by simp [hi, lo, boolT, atoms]⟩
    · rw [decide_eq_false lo]
      exact ⟨[], by simp [okSigs], by simp [hi, lo, boolT, atoms]⟩

theorem ctx4_zero (d : Dispatcher) (s e : Int) (G : List String) :
    Writes («context/4» d (dec s 0 e) .nil (.atom "false") (ctxF (atoms G))) (dec s 0 (clampE e)) := by
  obtain ⟨ES, hES, hx⟩ := exponent_limits_zero_clamp s e (.integer 1) (atoms G) (dec s 0 e) (.atom "false")
  obtain ⟨S, hS, hm⟩ := merge_signals_gen [] ES (by simp [okSigs]) hES
  simp only [atoms_nil] at hm
  simp only [«context/4», ctx_keys_struct, «context/5», dec_keys_coef, Term.atom.injEq, String.reduceEq,
    imp_self, reduceCtorEq, false_and, and_false, forall_const, hx, ofExcept_ok_bind, hm]
  exact handle_error_finish d S G hS _ _ rfl

theorem ctx4_rem (d : Dispatcher) (s : Int) (R : Nat) (e : Int) (hR : R < 10 ^ 34) (lo : -6176 ≤ e)
    (hi : e ≤ 6111) (G : List String) :
    Writes («context/4» d (dec s R e) .nil (.atom "false") (ctxF (atoms G))) (dec s R e) := by
  have hn := ndig_le_of_lt R 34 (by omega) hR
  simp only [«context/4», ctx_keys_struct]
  exact ctx5_writes d s R e [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩) hn lo (by omega) G

/-- The integer quotient of the operands aligned at the smaller exponent. -/
def remQ (A B : Nat) (e1 e2 : Int) : Nat :=
  A * 10 ^ (e1 - min e1 e2).toNat / (B * 10 ^ (e2 - min e1 e2).toNat)

/-- What `div_rem/2` returns. -/
def divRemT (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) : Term :=
  if remQ A B e1 e2 = 0 then .tuple #[dec (divSign s1 s2) 0 (clampE (e1 - e2)), dec s1 A e1]
  else .tuple #[dec (divSign s1 s2) (remQ A B e1 e2) 0,
    dec s1 (A * 10 ^ (e1 - min e1 e2).toNat - B * 10 ^ (e2 - min e1 e2).toNat * remQ A B e1 e2 : Nat)
      (min e1 e2)]

theorem div_rem_writes (D D' : Dispatcher) (hD : D.inner = some D') (s1 : Int) (A : Nat) (e1 s2 : Int)
    (B : Nat) (e2 : Int) (hA : A < 10 ^ 34) (hB0 : 0 < B) (hB : B < 10 ^ 34) (l1 : -6176 ≤ e1) (u1 : e1 ≤ 6111)
    (l2 : -6176 ≤ e2) (u2 : e2 ≤ 6111)
    (fits : A * 10 ^ (e1 - min e1 e2).toNat < B * 10 ^ (e2 - min e1 e2).toNat * 10 ^ 34) :
    Writes («div_rem/2» D (dec s1 A e1) (dec s2 B e2)) (divRemT s1 A e1 s2 B e2) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«div_rem/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_sign3, dec_keys_exp_sign, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  rw [divRemT, remQ]
  have hp : e1 - min e1 e2 = ((e1 - min e1 e2).toNat : Int) := by omega
  have hq : e2 - min e1 e2 = ((e2 - min e1 e2).toNat : Int) := by omega
  have ID := intdiv_gen (divSign s1 s2) A e1 B e2 _ _ hA hB0 hB hp hq fits
  have pq : (e1 - min e1 e2).toNat = 0 ∨ (e2 - min e1 e2).toNat = 0 := by omega
  generalize (e1 - min e1 e2).toNat = p at *
  generalize (e2 - min e1 e2).toNat = q at *
  have Dp : 0 < B * 10 ^ q := Nat.mul_pos hB0 (pow_pos10 _)
  have hfl : B * 10 ^ q * (A * 10 ^ p / (B * 10 ^ q)) ≤ A * 10 ^ p := Nat.mul_div_le _ _
  have hR : A * 10 ^ p - B * 10 ^ q * (A * 10 ^ p / (B * 10 ^ q)) < 10 ^ 34 := by
    have m := Nat.mod_lt (A * 10 ^ p) Dp
    rw [Nat.mod_eq_sub_mul_div] at m
    rcases pq with h | h <;> subst h
    · simp only [Nat.pow_zero, Nat.mul_one] at *; omega
    · simp only [Nat.pow_zero, Nat.mul_one] at *; omega
  have cast : ((A : Int) * 10 ^ p - B * ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) * 10 ^ q) =
      ((A * 10 ^ p - B * 10 ^ q * (A * 10 ^ p / (B * 10 ^ q)) : Nat) : Int) := by
    rw [Int.natCast_sub hfl]; push_cast; grind
  have mn : min e1 e2 = e1 - p := by omega
  have rem_ok : ∀ G : List String, ∀ sg t1 t2 : Int,
      Writes («exact_rem/4» D' (dec t1 A e1) (dec t2 B e2) (dec sg ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) 0)
        (ctxF (atoms G)))
        (dec t1 ((A * 10 ^ p - B * 10 ^ q * (A * 10 ^ p / (B * 10 ^ q)) : Nat) : Int) (min e1 e2)) := by
    intro G sg t1 t2
    rw [exact_rem_gen, show (e1 - min e1 e2).toNat = p by omega, show (e2 - min e1 e2).toNat = q by omega, cast]
    exact ctx4_rem D' t1 _ _ hR (by omega) (by omega) G
  split
  · split
    · rename_i heq; simp at heq; omega
    split
    · rename_i heq; simp at heq; omega
    rename_i heq _ _ _ _
    have a0 : A = 0 := by simp at heq; omega
    have z : A * 10 ^ p / (B * 10 ^ q) = 0 := by subst a0; simp
    by_cases hs : s1 = s2 <;>
      simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
        rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
      apply writes_ctx_get <;> intro G <;>
      simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte,
        Erlang.erlang.«-/2_integers», bind_assoc] <;>
      exact writes_bind (ctx4_zero D' _ _ G) (writes_bind (ctx4_rem D' _ A e1 hA l1 u1 G) (writes_ok _))
  · split
    · rename_i heq; simp at heq; omega
    by_cases z : A * 10 ^ p / (B * 10 ^ q) = 0
    · by_cases hs : s1 = s2 <;>
        simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
          rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
        apply writes_ctx_get <;> intro G <;>
        simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte,
          Erlang.erlang.«-/2_integers», bind_assoc] <;>
        exact writes_bind (ctx4_zero D' _ _ G) (writes_bind (ctx4_rem D' _ A e1 hA l1 u1 G) (writes_ok _))
    · by_cases hs : s1 = s2 <;>
        simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
          rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
        apply writes_ctx_get <;> intro G <;>
        simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte, bind_assoc] <;>
        exact writes_bind (rem_ok G _ _ _) (writes_ok _)

end DecimalLaws
