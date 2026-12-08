module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.PrecisionLawsTest
public import Erlang.program
public import DecimalLaws.Finite
public import DecimalLaws.AnyCtx4
public import DecimalLaws.PrecSpec
public import DecimalLaws.PrecWith

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Under `Context.with/2` with any precision and rounding mode, `mult/2` of two
finite decimals with nonzero coefficients returns the exact product rounded as
`rounded_to/3` does whenever that is normal (`mult_precision`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.PrecisionLawsTest Elixir.DecimalLaws

theorem mult_codeA (n : Nat) (s1 e1 s2 e2 : Int) (c1 c2 : Nat) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n)
        (dec (if s1 = s2 then 1 else -1) (c1 * c2 : Nat) (e1 + e2)) := by
  rw [ofTable_succ, «mult/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«==/2_integers», Result.ofExcept_ok, rok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Result.pure_eq_ok, Int.natCast_mul]
  by_cases h : s1 = s2 <;> simp only [h, ↓reduceIte, Term.«true», Term.«false», rok_bind]

theorem rndCtx_false (P : Nat) (m : Mode) (s : Int) (c : Nat) (e : Int) (hP : 1 ≤ P) :
    rndCtx P m s c e false = rndL P m s c e := by
  unfold rndCtx
  by_cases h : P < ndig c
  · rw [ite_t h, rndC_eq P m s c e hP h]
  · rw [ite_f h]; unfold rndL; rw [ite_f h]

theorem context1_reach (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} (h : CtxOk E P m .nil)
    (hP : 1 ≤ P) (s : Int) (c : Nat) (e : Int) (c0 : c ≠ 0)
    (n1 : -6143 ≤ (rndL P m s c e).2.2 + ndig (rndL P m s c e).2.1 - 1)
    (n2 : (rndL P m s c e).2.2 + ndig (rndL P m s c e).2.1 - 1 ≤ 6144)
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env', Reach env («context/1» D (dec s c e)) (decA (rndL P m s c e)) env' := by
  simp only [«context/1», «context/2», «context/3»]
  rw [ctx_get_bind]
  rw [← rndCtx_false P m s c e hP] at n1 n2 ⊢
  obtain ⟨env', hr⟩ := ctx4_any D (G := []) h hP s c e false c0 (fun h => by cases h) n1 n2 env
  refine ⟨env', Reach.get ?_⟩
  rw [henv]
  exact hr

theorem sign_mul_ite (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    s1 * s2 = if s1 = s2 then 1 else -1 := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl

theorem with_seq (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} (h : CtxOk E P m .nil)
    (hP : 1 ≤ P) (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = .map E → ∃ env', Reach env (D.call f #[]) v env')
    (k : Term → Result Term) (w : Term) (hk : ∀ env, ∃ env', Reach env (k v) w env') :
    Lynx.sequential (Elixir.Decimal.Context.«with/2» D (.map E) f >>= k) = .ok w := by
  obtain ⟨env1, h1⟩ := with_reach D h hP f hf v hbody
  obtain ⟨env2, h2⟩ := hk env1
  exact seq_reach (Reach.bind h1 h2)

theorem int_pos_nat {p : Term} (h1 : Erlang.erlang.«is_integer/1» p = .ok Term.true)
    (h2 : Erlang.erlang.«>/2» p (.integer 0) = .ok Term.true) : ∃ P : Nat, 1 ≤ P ∧ p = .integer P := by
  obtain ⟨i, rfl⟩ := is_integer_spec h1
  simp only [cmp_gt] at h2
  have : 0 < i := by
    by_cases q : 0 < i
    · exact q
    · simp [q, boolT] at h2
  exact ⟨i.toNat, by omega, by simp; omega⟩

theorem mult_precision (x y p mode : Term) (requires : «mult_precision:requires/4» x y p mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «mult_precision:ensures/4» Erlang.program.fun_table depth x y p mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«mult_precision:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨⟨⟨fx, fy⟩, hint⟩, hpos⟩, hmode⟩, hc1⟩, hc2⟩, hn⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e2, hs2, rfl⟩ := finite_spec fy
  obtain ⟨P, hP, rfl⟩ := int_pos_nat hint hpos
  obtain ⟨m, rfl⟩ := mode_spec (by simpa using hmode)
  simp [Erlang.erlang.«element/2», cmp_ne, boolT] at hc1 hc2
  have hprod : «product/2» (.tuple #[.integer s1, .integer c1, .integer e1]) (.tuple #[.integer s2, .integer c2, .integer e2])
      = .ok (.tuple #[.integer (s1 * s2), .integer (c1 * c2 : Nat), .integer (e1 + e2)]) := by
    simp [«product/2»]
  simp only [hprod, Lynx.Except.ok_bind, rounded_to_spec] at hn
  have hn' := normal_at_spec _ _ _ hn
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «mult_precision:ensures/4», pure_bind]
  apply with_seq (P := P) (m := m) (v := decA (rndL P m (s1 * s2) (c1 * c2) (e1 + e2)))
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.PrecisionLawsTest:-mult_precision:ensures/4-fun-0-/0».call,
      «-mult_precision:ensures/4-fun-0-/2», decimal_tuple, ofExcept_ok_bind, mult_codeA,
      ← sign_mul_ite s1 s2 hs1 hs2]
    exact context1_reach _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP _ _ _ (Nat.mul_ne_zero hc1 hc2)
      hn'.1 hn'.2 env henv
  · intro env
    refine ⟨env, ?_⟩
    simp only [hprod, rounded_to_spec, decimal_tuple, ofExcept_ok_bind, rok_bind, Erlang.erlang.«==/2_self»,
      Result.ofExcept_ok]
    exact Reach.ok _ _

end DecimalLaws
