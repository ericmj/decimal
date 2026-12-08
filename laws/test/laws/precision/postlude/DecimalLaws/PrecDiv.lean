module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.PrecisionLawsTest
public import Erlang.program
public import DecimalLaws.PrecDivMath
public import DecimalLaws.PrecMult

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Under `Context.with/2` with any precision and rounding mode, `div/2` of two
finite decimals with nonzero coefficients returns a decimal of fewer than
`10 ^ P` coefficient with the value of the quotient rounded as
`divided_to/4` does, whenever that is normal (`div_precision`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.PrecisionLawsTest Elixir.DecimalLaws

theorem div_precision (x y p mode : Term) (requires : «div_precision:requires/4» x y p mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_precision:ensures/4» Erlang.program.fun_table depth x y p mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«div_precision:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨⟨⟨fx, fy⟩, hc1⟩, hc2⟩, hint⟩, hpos⟩, hmode⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  obtain ⟨P, hP, rfl⟩ := int_pos_nat hint hpos
  obtain ⟨m, rfl⟩ := mode_spec (by simpa using hmode)
  simp [Erlang.erlang.«element/2», cmp_ne, boolT] at hc1 hc2
  rw [divided_to_spec _ _ _ _ _ _ P m (by omega) (by omega), Lynx.Except.ok_bind] at hn
  have hn' := normal_at_spec _ _ _ hn
  rw [sign_mul_ite s1 s2 hs1 hs2] at hn'
  obtain ⟨same1, sameLt, sameAdj, sameVal⟩ :=
    divCode_same P m (if s1 = s2 then 1 else -1) c1 c2 e1 e2 hP (by omega) (by omega)
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «div_precision:ensures/4», pure_bind]
  apply with_seq (P := P) (m := m) (v := decA (divCode P m (if s1 = s2 then 1 else -1) c1 c2 e1 e2))
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.PrecisionLawsTest:-div_precision:ensures/4-fun-0-/0».call,
      «-div_precision:ensures/4-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    exact div_reach _ _ (ofTable_inner Erlang.program.fun_table n) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      hP s1 c1 e1 s2 c2 e2 (by omega) (by omega) (by omega) (by omega) env henv
  · intro env
    refine ⟨env, ?_⟩
    simp only [divided_to_spec _ _ _ _ _ _ P m (by omega : 1 ≤ c1) (by omega : 1 ≤ c2), sign_mul_ite s1 s2 hs1 hs2,
      ofExcept_ok_bind, decA]
    rw [same_value_spec _ _ _ _ _ _ P sameLt (by rw [same1]; simp only [Int.mul_assoc]; congr 1; exact_mod_cast sameVal)]
    exact Reach.ok _ _

end DecimalLaws
