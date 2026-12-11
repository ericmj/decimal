module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SignalsLawsTest
public import Erlang.program
public import DecimalLaws.Finite
public import DecimalLaws.SigMult
public import DecimalLaws.SigDivMath

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The default context, from a fresh process, records in its flags what
dividing two finite decimals to 34 digits loses (`div_flags`): Inexact and
Rounded when the quotient has a nonzero digit past its 34th, and Rounded alone
when it is exact in 34 digits at an exponent above `exp(x) - exp(y)`. The
flags `div/2` records (`div_flags_reach`), sorted, are those
`expected_div_flags/2` lists (`divFl_sorted`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SignalsLawsTest

theorem flags_after_sorted (D : Dispatcher) (f : Term) (env : Environment) (F F' : List String)
    (hbody : ∃ v env1 E1, Reach env (D.call f #[]) v env1 ∧ ctxVal env1 = .map E1 ∧
      CtxOk E1 34 .half_up (atoms F))
    (hs : Erlang.lists.«sort/1» (atoms F) = .ok (atoms F')) :
    ∃ env', Reach env («flags_after/1» D f) (atoms F') env' := by
  obtain ⟨v, env1, E1, h1, he1, hE1⟩ := hbody
  refine ⟨env1, ?_⟩
  simp only [«flags_after/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  have hk : Term.getMapKeys [.atom "flags"] (.map E1) = [atoms F] := gmk (by simp [List.mapM_cons, hE1.flags])
  simp only [rok_bind, hk, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

theorem div_flags (x y : Term) (requires : «div_flags:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_flags:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«div_flags:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨fx, fy⟩, hc1⟩, hc2⟩, hlo⟩, hhi⟩ := requires
  obtain ⟨s1, c1, e1, -, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, -, rfl⟩ := finite_spec fy
  simp [Erlang.erlang.«element/2», cmp_ne, boolT] at hc1 hc2
  simp only [quotient_spec _ _ _ _ _ _ hc2, Lynx.Except.ok_bind, adjusted_spec, cmp_ge, cmp_lt] at hlo hhi
  have adj := div_adjusted c1 c2 (by omega) (by omega)
  have lo : -6143 ≤ e1 - e2 - (divAdjP c1 c2).2.2 := by
    by_cases q : -6143 ≤ e1 - e2 - divScale 34 c1 c2 + ndig (c1 * 10 ^ divScale 34 c1 c2 / c2) - 1
    · omega
    · simp [q, boolT] at hlo
  have hi : e1 - e2 - (divAdjP c1 c2).2.2 < 6144 := by
    by_cases q : e1 - e2 - divScale 34 c1 c2 + ndig (c1 * 10 ^ divScale 34 c1 c2 / c2) - 1 < 6144
    · omega
    · simp [q, boolT] at hhi
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «div_flags:ensures/2», pure_bind]
  have hbody : ∃ v env1 E1, Reach {} ((Dispatcher.ofTable Erlang.program.fun_table (n + 2)).call
      (.function false "Elixir.Decimal.SignalsLawsTest" "-div_flags:ensures/2-fun-0-" 0
        #[.tuple #[.integer s1, .integer c1, .integer e1], .tuple #[.integer s2, .integer c2, .integer e2]]) #[])
      v env1 ∧ ctxVal env1 = .map E1 ∧ CtxOk E1 34 .half_up (atoms (divFl c1 c2)) := by
    simp only [Erlang.program.«Elixir.Decimal.SignalsLawsTest:-div_flags:ensures/2-fun-0-/0».call,
      «-div_flags:ensures/2-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    exact div_flags_reach _ _ (ofTable_inner _ n) defE_ok s1 c1 e1 s2 c2 e2 (by omega) (by omega) lo hi {}
      ctxVal_empty
  obtain ⟨env', hf⟩ := flags_after_sorted _ _ {} _ _ hbody (divFl_sorted c1 c2 (by omega) (by omega))
  refine seq_reach (env' := env') (Reach.bind hf ?_)
  simp only [expected_div_spec s1 c1 e1 s2 c2 e2 (by omega) (by omega), Result.ofExcept_ok, rok_bind,
    Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

end DecimalLaws
