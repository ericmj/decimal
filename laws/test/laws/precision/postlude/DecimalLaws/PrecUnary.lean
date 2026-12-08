module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.PrecisionLawsTest
public import Erlang.program
public import DecimalLaws.AnyCtx5
public import DecimalLaws.PrecMult

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Under `Context.with/2` with any precision and rounding mode, `negate/1`,
`abs/1` and `apply_context/1` of a finite decimal run `context/1` on it with
the sign changed, which rounds it as `rounded_to/3` does whenever that is
normal, zeros included (`negate_precision`, `abs_precision`,
`apply_context_precision`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.PrecisionLawsTest Elixir.DecimalLaws

/-- `context/1` rounds any finite decimal as `rounded_to/3` does when that is normal. -/
theorem context1_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} (h : CtxOk E P m .nil)
    (hP : 1 ≤ P) (s : Int) (c : Nat) (e : Int)
    (n1 : -6143 ≤ (rndL P m s c e).2.2 + ndig (rndL P m s c e).2.1 - 1)
    (n2 : (rndL P m s c e).2.2 + ndig (rndL P m s c e).2.1 - 1 ≤ 6144)
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env', Reach env («context/1» D (dec s c e)) (decA (rndL P m s c e)) env' := by
  by_cases c0 : c = 0
  · subst c0
    have r : rndL P m s 0 e = (s, 0, e) := by unfold rndL; rw [ndig_zero, ite_f (by omega)]
    rw [r] at n1 n2 ⊢
    simp only [ndig_zero] at n1 n2
    simp only [«context/1», «context/2», «context/3»]
    rw [ctx_get_bind]
    obtain ⟨env', hr⟩ := ctx4_zero_any D h s e (by omega) (by omega) env
    refine ⟨env', Reach.get ?_⟩
    rw [henv]
    simp only [decA, Int.natCast_zero]
    exact hr
  · exact context1_reach D h hP s c e c0 n1 n2 env henv

theorem update_sign_decP (s c e s' : Int) :
    Erlang.maps.«update/3» (.atom "sign") (.integer s') (dec s c e) = .ok (dec s' c e) := by
  simp [Erlang.maps.«update/3», Term.mapPut, dec]

theorem negate_codeP (n : Nat) (s c e : Int) :
    «negate/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s c e) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n) (dec (-s) c e) := by
  rw [ofTable_succ, «negate/1».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«-/1_integer», Result.ofExcept_ok, rok_bind, is_map_dec, Result.guard_eq,
    Result.tryWith_ok, update_sign_decP, Term.true]

theorem abs_codeP (D : Dispatcher) (s c e : Int) :
    «abs/1» D (dec s c e) = «context/1» D (dec 1 c e) := by
  rw [«abs/1».eq_def]
  dl_maps
  simp only [Result.ofExcept_ok, rok_bind, is_map_dec, Result.guard_eq, Result.tryWith_ok, update_sign_decP,
    Term.true]

theorem apply_context_codeP (D : Dispatcher) (s c e : Int) :
    «apply_context/1» D (dec s c e) = «context/1» D (dec s c e) := by
  rw [«apply_context/1».eq_def]
  dl_maps

theorem unary_req {x p mode : Term} (f : Term → Except Exception Term)
    (requires : Lynx.Except.andAlso (Lynx.Except.andAlso (Lynx.Except.andAlso (Lynx.Except.andAlso
      («finite?/1» x) (Erlang.erlang.«is_integer/1» p) true) (Erlang.erlang.«>/2» p (.integer 0)) true)
      (.ok (mode.isMember [.atom "down", .atom "half_up", .atom "half_even", .atom "ceiling", .atom "floor",
        .atom "half_down", .atom "up"])) true)
      (f x >>= fun _a => «rounded_to/3» _a p mode >>= fun _b => «normal_at?/1» _b) true = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, ∃ P : Nat, ∃ m : Mode, (s = 1 ∨ s = -1) ∧ 1 ≤ P ∧
      x = .tuple #[.integer s, .integer c, .integer e] ∧ p = .integer P ∧ mode = .atom m.name ∧
      (f (.tuple #[.integer s, .integer c, .integer e]) >>= fun _a => «rounded_to/3» _a (.integer P)
        (.atom m.name) >>= fun _b => «normal_at?/1» _b) = .ok Term.true := by
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨fx, hint⟩, hpos⟩, hmode⟩, hn⟩ := requires
  obtain ⟨s, c, e, hs, rfl⟩ := finite_spec fx
  obtain ⟨P, hP, rfl⟩ := int_pos_nat hint hpos
  obtain ⟨m, rfl⟩ := mode_spec (by simpa using hmode)
  exact ⟨s, c, e, P, m, hs, hP, rfl, rfl, rfl, hn⟩

theorem negate_precision (x p mode : Term) (requires : «negate_precision:requires/3» x p mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «negate_precision:ensures/3» Erlang.program.fun_table depth x p mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, P, m, -, hP, rfl, rfl, rfl, hn⟩ := unary_req «negated/1» requires
  have hneg : «negated/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer (-s), .integer c, .integer e]) := by simp [«negated/1»]
  simp only [hneg, Lynx.Except.ok_bind, rounded_to_spec] at hn
  have hn' := normal_at_spec _ _ _ hn
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «negate_precision:ensures/3», pure_bind]
  apply with_seq (P := P) (m := m) (v := decA (rndL P m (-s) c e))
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.PrecisionLawsTest:-negate_precision:ensures/3-fun-0-/0».call,
      «-negate_precision:ensures/3-fun-0-/1», decimal_tuple, ofExcept_ok_bind, negate_codeP]
    exact context1_any _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP _ _ _ hn'.1 hn'.2 env henv
  · intro env
    refine ⟨env, ?_⟩
    simp only [hneg, rounded_to_spec, decimal_tuple, ofExcept_ok_bind, rok_bind, Erlang.erlang.«==/2_self»,
      Result.ofExcept_ok]
    exact Reach.ok _ _

theorem abs_precision (x p mode : Term) (requires : «abs_precision:requires/3» x p mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «abs_precision:ensures/3» Erlang.program.fun_table depth x p mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, P, m, -, hP, rfl, rfl, rfl, hn⟩ := unary_req «absolute/1» requires
  have habs : «absolute/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer 1, .integer c, .integer e]) := by simp [«absolute/1»]
  simp only [habs, Lynx.Except.ok_bind, rounded_to_spec] at hn
  have hn' := normal_at_spec _ _ _ hn
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «abs_precision:ensures/3», pure_bind]
  apply with_seq (P := P) (m := m) (v := decA (rndL P m 1 c e))
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.PrecisionLawsTest:-abs_precision:ensures/3-fun-0-/0».call,
      «-abs_precision:ensures/3-fun-0-/1», decimal_tuple, ofExcept_ok_bind, abs_codeP]
    exact context1_any _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP _ _ _ hn'.1 hn'.2 env henv
  · intro env
    refine ⟨env, ?_⟩
    simp only [habs, rounded_to_spec, decimal_tuple, ofExcept_ok_bind, rok_bind, Erlang.erlang.«==/2_self»,
      Result.ofExcept_ok]
    exact Reach.ok _ _

theorem apply_context_precision (x p mode : Term)
    (requires : «apply_context_precision:requires/3» x p mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «apply_context_precision:ensures/3» Erlang.program.fun_table depth x p mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s, c, e, P, m, -, hP, rfl, rfl, rfl, hn⟩ := unary_req (fun t => .ok t) requires
  simp only [Lynx.Except.ok_bind, rounded_to_spec] at hn
  have hn' := normal_at_spec _ _ _ hn
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «apply_context_precision:ensures/3», pure_bind]
  apply with_seq (P := P) (m := m) (v := decA (rndL P m s c e))
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.PrecisionLawsTest:-apply_context_precision:ensures/3-fun-0-/0».call,
      «-apply_context_precision:ensures/3-fun-0-/1», decimal_tuple, ofExcept_ok_bind, apply_context_codeP]
    exact context1_any _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP _ _ _ hn'.1 hn'.2 env henv
  · intro env
    refine ⟨env, ?_⟩
    simp only [rounded_to_spec, decimal_tuple, ofExcept_ok_bind, rok_bind, Erlang.erlang.«==/2_self»,
      Result.ofExcept_ok]
    exact Reach.ok _ _

end DecimalLaws
