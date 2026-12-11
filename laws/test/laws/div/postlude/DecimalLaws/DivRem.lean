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
quotient is `N / D`, which the exponent limits keep without signals
(`exponent_limits_mid`), and the remainder `N - D * (N / D)` at that exponent,
which `context/4` returns as is; a zero quotient has exponent 0, and the
remainder is then `N` at that exponent.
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

theorem exact_rem_gen (d : Dispatcher) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 s Q : Int) (S F : Term) :
    «exact_rem/5» d (dec s1 A e1) (dec s2 B e2) (dec s Q 0) S F =
      «context/4» d (dec s1 ((A : Int) * 10 ^ (e1 - min e1 e2).toNat - B * Q * 10 ^ (e2 - min e1 e2).toNat)
        (min e1 e2)) S (.atom "false") F := by
  rw [«exact_rem/5»]
  simp only [dec_keys_struct, dec_keys_coef, dec_keys4, dec_keys3, Erlang.erlang.«*/2_integers», rofe, rok_bind,
    add_align_spec, Erlang.erlang.«-/2_integers», min_int, rpure]

theorem dec_keys_coef_alone (s c e : Int) : Term.getMapKeys [.atom "coef"] (dec s c e) = [.integer c] := id rfl

theorem update_coef_dec (s c e c' : Int) :
    Erlang.maps.«update/3» (.atom "coef") (.integer c') (dec s c e) = .ok (dec s c' e) := id rfl

theorem zero_quotient_rem_gen (d : Dispatcher) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int)
    (F : Term) :
    «zero_quotient_rem/3» d (dec s1 A e1) (dec s2 B e2) F =
      «context/4» d (dec s1 ((A : Int) * 10 ^ (e1 - min e1 e2).toNat) (min e1 e2)) .nil (.atom "false") F := by
  unfold «zero_quotient_rem/3»
  simp only [dec_keys3, dec_keys_struct_exp, cmp_gt, rofe, Result.guard_eq, Result.tryWith_ok]
  by_cases gt : e2 < e1
  · obtain ⟨j, hj⟩ : ∃ j : Nat, e1 - e2 = j := ⟨(e1 - e2).toNat, by omega⟩
    rw [decide_eq_true gt, boolT_true, show min e1 e2 = e2 by omega, hj]
    simp only [cmp_eq, rofe, rok_bind, Erlang.erlang.«-/2_integers», hj, pow10_nat, Erlang.erlang.«*/2_integers»,
      Int.toNat_natCast, is_map_dec, Result.guard_eq, Result.tryWith_ok, Term.true]
    by_cases a0 : (A : Int) = 0
    · simp only [a0, decide_true, boolT_true, rpure, rok_bind, update_coef_dec, update_exp_dec, rofe, Int.zero_mul]
    · simp only [a0, decide_false, boolT_false, rok_bind, update_coef_dec, update_exp_dec, rofe]
  · rw [decide_eq_false gt, boolT_false, show min e1 e2 = e1 by omega]
    simp

theorem ctx4_rem (d : Dispatcher) (s : Int) (R : Nat) (e : Int) (hR : R < 10 ^ 34) (lo : -6176 ≤ e)
    (hi : e ≤ 6111) (G : List String) :
    Writes («context/4» d (dec s R e) .nil (.atom "false") (ctxF (atoms G))) (dec s R e) := by
  have hn := ndig_le_of_lt R 34 (by omega) hR
  simp only [«context/4», ctx_keys_struct]
  exact ctx5_writes d s R e [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩) hn lo (by omega) G

/-- With a zero quotient the remainder is the dividend at the smaller exponent. -/
theorem zero_rem_writes (d : Dispatcher) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (p : Nat)
    (hp : e1 - min e1 e2 = p) (hR : A * 10 ^ p < 10 ^ 34) (lo : -6176 ≤ min e1 e2) (hi : min e1 e2 ≤ 6111)
    (G : List String) :
    Writes («zero_quotient_rem/3» d (dec s1 A e1) (dec s2 B e2) (ctxF (atoms G)))
      (dec s1 ((A * 10 ^ p : Nat) : Int) (min e1 e2)) := by
  rw [zero_quotient_rem_gen, show (e1 - min e1 e2).toNat = p by omega,
    show (A : Int) * 10 ^ p = ((A * 10 ^ p : Nat) : Int) by push_cast; rfl]
  exact ctx4_rem d s1 _ _ hR lo hi G

theorem ctx4_zero (d : Dispatcher) (s : Int) (G : List String) :
    Writes («context/4» d (dec s 0 0) .nil (.atom "false") (ctxF (atoms G))) (dec s 0 0) :=
  ctx4_rem d s 0 0 (pow_pos10 34) (by omega) (by omega) G

/-- The integer quotient of the operands aligned at the smaller exponent. -/
def remQ (A B : Nat) (e1 e2 : Int) : Nat :=
  A * 10 ^ (e1 - min e1 e2).toNat / (B * 10 ^ (e2 - min e1 e2).toNat)

/-- What `div_rem/2` returns. -/
def divRemT (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) : Term :=
  if remQ A B e1 e2 = 0 then .tuple #[dec (divSign s1 s2) 0 0,
    dec s1 (A * 10 ^ (e1 - min e1 e2).toNat - B * 10 ^ (e2 - min e1 e2).toNat * remQ A B e1 e2 : Nat)
      (min e1 e2)]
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
      Writes («exact_rem/5» D' (dec t1 A e1) (dec t2 B e2) (dec sg ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) 0)
        .nil (ctxF (atoms G)))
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
    have hz : A * 10 ^ p < 10 ^ 34 := by have h := hR; rw [z, Nat.mul_zero, Nat.sub_zero] at h; exact h
    by_cases hs : s1 = s2 <;>
      simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
        rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
      apply writes_ctx_get <;> intro G <;>
      simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte, bind_assoc,
        Nat.mul_zero, Nat.sub_zero] <;>
      exact writes_bind (ctx4_zero D' _ G)
        (writes_bind (zero_rem_writes D' _ A e1 _ B e2 p hp hz (by omega) (by omega) G) (writes_ok _))
  · split
    · rename_i heq; simp at heq; omega
    by_cases z : A * 10 ^ p / (B * 10 ^ q) = 0
    · have hz : A * 10 ^ p < 10 ^ 34 := by have h := hR; rw [z, Nat.mul_zero, Nat.sub_zero] at h; exact h
      by_cases hs : s1 = s2 <;>
        simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
          rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
        apply writes_ctx_get <;> intro G <;>
        simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte, bind_assoc,
          Nat.mul_zero, Nat.sub_zero] <;>
        exact writes_bind (ctx4_zero D' _ G)
          (writes_bind (zero_rem_writes D' _ A e1 _ B e2 p hp hz (by omega) (by omega) G) (writes_ok _))
    · have el : ∀ (G : List String) (sg : Int),
          «exponent_limits/5» (dec sg ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) 0)
            (.integer (ndig (A * 10 ^ p / (B * 10 ^ q)))) (ctxF (atoms G))
            (dec sg ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) 0) (.atom "false") =
            .ok (.tuple #[dec sg ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) 0, atoms []]) := by
        intro G sg
        have Qlt : A * 10 ^ p / (B * 10 ^ q) < 10 ^ 34 := (Nat.div_lt_iff_lt_mul Dp).mpr (by grind)
        have := ndig_le_of_lt _ 34 (by omega) Qlt
        have := ndig_pos (A * 10 ^ p / (B * 10 ^ q))
        exact exponent_limits_mid sg _ 0 _ (atoms G) _ _ z (by omega) (by omega)
      by_cases hs : s1 = s2 <;>
        simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
          rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
        apply writes_ctx_get <;> intro G <;>
        simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte, bind_assoc,
          dec_keys_coef_alone, coef_length_nat, el, atoms_nil] <;>
        exact writes_bind (rem_ok G _ _ _) (writes_ok _)

end DecimalLaws
