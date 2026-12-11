module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.DivLawsTest
public import Erlang.program
public import DecimalLaws.DivRem
public import DecimalLaws.DivRemLaws

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`Decimal.div_int/2` and `Decimal.rem/2` on the operands of `div_rem/2`: from any
good process dictionary each returns its half of `divRemT` and leaves a good
dictionary, so calling `div_rem/2`, `div_int/2` and `rem/2` in turn gives the
same pair. The remainder of `rem/2` has the smaller exponent of the operands.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- What `div_int/2` returns. -/
def divIntT (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) : Term :=
  if remQ A B e1 e2 = 0 then dec (divSign s1 s2) 0 0
  else dec (divSign s1 s2) (remQ A B e1 e2) 0

/-- What `rem/2` returns. -/
def remT (s1 : Int) (A : Nat) (e1 : Int) (B : Nat) (e2 : Int) : Term :=
  dec s1 (A * 10 ^ (e1 - min e1 e2).toNat - B * 10 ^ (e2 - min e1 e2).toNat * remQ A B e1 e2 : Nat)
    (min e1 e2)

theorem divRemT_split (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) :
    divRemT s1 A e1 s2 B e2 = .tuple #[divIntT s1 A e1 s2 B e2, remT s1 A e1 B e2] := by
  unfold divRemT divIntT remT
  split <;> rfl

theorem div_int_writes (D D' : Dispatcher) (hD : D.inner = some D') (s1 : Int) (A : Nat) (e1 s2 : Int)
    (B : Nat) (e2 : Int) (hA : A < 10 ^ 34) (hB0 : 0 < B) (hB : B < 10 ^ 34)
    (fits : A * 10 ^ (e1 - min e1 e2).toNat < B * 10 ^ (e2 - min e1 e2).toNat * 10 ^ 34) :
    Writes («div_int/2» D (dec s1 A e1) (dec s2 B e2)) (divIntT s1 A e1 s2 B e2) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«div_int/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_sign3, dec_keys_exp_sign, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  rw [divIntT, remQ]
  have hp : e1 - min e1 e2 = ((e1 - min e1 e2).toNat : Int) := by omega
  have hq : e2 - min e1 e2 = ((e2 - min e1 e2).toNat : Int) := by omega
  have ID := intdiv_gen (divSign s1 s2) A e1 B e2 _ _ hA hB0 hB hp hq fits
  generalize (e1 - min e1 e2).toNat = p at *
  generalize (e2 - min e1 e2).toNat = q at *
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
      simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte, bind_assoc] <;>
      exact ctx4_zero D' _ G
  · split
    · rename_i heq; simp at heq; omega
    by_cases z : A * 10 ^ p / (B * 10 ^ q) = 0
    · by_cases hs : s1 = s2 <;>
        simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
          rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
        apply writes_ctx_get <;> intro G <;>
        simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte, bind_assoc] <;>
        exact ctx4_zero D' _ G
    · by_cases hs : s1 = s2 <;>
        simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
          rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
        apply writes_ctx_get <;> intro G <;>
        simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte, bind_assoc] <;>
        exact ctx4_rem D' _ _ 0 ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hB0 (pow_pos10 _))).mpr (by grind))
          (by omega) (by omega) G

theorem rem_writes (D D' : Dispatcher) (hD : D.inner = some D') (s1 : Int) (A : Nat) (e1 s2 : Int)
    (B : Nat) (e2 : Int) (hA : A < 10 ^ 34) (hB0 : 0 < B) (hB : B < 10 ^ 34) (l1 : -6176 ≤ e1) (u1 : e1 ≤ 6111)
    (l2 : -6176 ≤ e2) (u2 : e2 ≤ 6111)
    (fits : A * 10 ^ (e1 - min e1 e2).toNat < B * 10 ^ (e2 - min e1 e2).toNat * 10 ^ 34) :
    Writes («rem/2» D (dec s1 A e1) (dec s2 B e2)) (remT s1 A e1 B e2) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«rem/2», dec_keys_coef, dec_keys_struct, dec_keys_coef_sign3, dec_keys_exp_sign, dec_keys4,
    dec_keys_sign, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false]
  rw [remT, remQ]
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
  have rem_ok : ∀ G : List String, ∀ sg t1 t2 : Int,
      Writes («exact_rem/5» D' (dec t1 A e1) (dec t2 B e2) (dec sg ((A * 10 ^ p / (B * 10 ^ q) : Nat) : Int) 0)
        .nil (ctxF (atoms G)))
        (dec t1 ((A * 10 ^ p - B * 10 ^ q * (A * 10 ^ p / (B * 10 ^ q)) : Nat) : Int) (min e1 e2)) := by
    intro G sg t1 t2
    rw [exact_rem_gen, show (e1 - min e1 e2).toNat = p by omega, show (e2 - min e1 e2).toNat = q by omega, cast]
    exact ctx4_rem D' t1 _ _ hR (by omega) (by omega) G
  split
  · rename_i heq; simp at heq; omega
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
        exact zero_rem_writes D' _ A e1 _ B e2 p hp hz (by omega) (by omega) G
    · by_cases hs : s1 = s2 <;>
        simp only [hs, divSign, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.true, Term.false,
          rofe, rok_bind, bind_assoc, rpure] at ID ⊢ <;>
        apply writes_ctx_get <;> intro G <;>
        simp only [ctx_keys_precision, rpure, rok_bind, ID, ofExcept_ok_bind, z, ↓reduceIte, bind_assoc] <;>
        exact rem_ok G _ _ _

open Elixir.Decimal.DivLawsTest in
theorem div_rem_split (x y : Term) (requires : «div_rem_split:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_rem_split:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  have same : «div_rem_split:requires/2» x y = «div_rem_identity:requires/2» x y := by
    unfold «div_rem_split:requires/2» «div_rem_identity:requires/2»; rfl
  rw [same] at requires
  obtain ⟨s1, A, e1, s2, B, e2, -, -, hA, hB0, hB, l1, u1, l2, u2, fits, rfl, rfl⟩ := div_rem_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  apply seq_writes
  simp only [Lynx.apply_eq, «div_rem_split:ensures/2», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (div_rem_writes _ _ hD s1 A e1 s2 B e2 hA hB0 hB l1 u1 l2 u2 fits)
  apply writes_bind (div_int_writes _ _ hD s1 A e1 s2 B e2 hA hB0 hB fits)
  apply writes_bind (rem_writes _ _ hD s1 A e1 s2 B e2 hA hB0 hB l1 u1 l2 u2 fits)
  rw [divRemT_split, Erlang.erlang.«==/2_self»]
  exact writes_ok _

open Elixir.Decimal.DivLawsTest in
theorem rem_exponent (x y : Term) (requires : «rem_exponent:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «rem_exponent:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  have same : «rem_exponent:requires/2» x y = «div_rem_identity:requires/2» x y := by
    unfold «rem_exponent:requires/2» «div_rem_identity:requires/2»; rfl
  rw [same] at requires
  obtain ⟨s1, A, e1, s2, B, e2, -, -, hA, hB0, hB, l1, u1, l2, u2, fits, rfl, rfl⟩ := div_rem_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  apply seq_writes
  simp only [Lynx.apply_eq, «rem_exponent:ensures/2», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (rem_writes _ _ hD s1 A e1 s2 B e2 hA hB0 hB l1 u1 l2 u2 fits)
  have x3 : Erlang.erlang.«element/2» (.integer 3) (.tuple #[.integer s1, .integer A, .integer e1]) =
      .ok (.integer e1) := id rfl
  have y3 : Erlang.erlang.«element/2» (.integer 3) (.tuple #[.integer s2, .integer B, .integer e2]) =
      .ok (.integer e2) := id rfl
  simp only [remT, dec_keys_exp, rpure, rok_bind, x3, y3, min_int, ofExcept_ok_bind, cmp_eq, decide_true,
    boolT_true, rofe]
  exact writes_ok _

end DecimalLaws
