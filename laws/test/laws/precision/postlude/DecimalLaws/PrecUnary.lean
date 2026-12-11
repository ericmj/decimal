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
`apply_context_precision`). `negate/1` of a zero reads the rounding mode and
gives +0, or flips the sign under `:floor` (`negS`).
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

/-- The sign `negated/2` and `negate/1` give: flipped, but a zero is +0, except
that +0 is -0 under `:floor`. -/
def negS (m : Mode) (s : Int) (c : Nat) : Int := if c = 0 then (if m = .floor then -s else 1) else -s

theorem negated_spec (s : Int) (c : Nat) (e : Int) (m : Mode) :
    «negated/2» (.tuple #[.integer s, .integer c, .integer e]) (.atom m.name) =
      .ok (.tuple #[.integer (negS m s c), .integer c, .integer e]) := by
  by_cases c0 : c = 0
  · subst c0
    cases m <;> simp [«negated/2», negS, Mode.name, Erlang.erlang.«-/1_integer»]
  · have c0' : (c : Int) ≠ 0 := by omega
    cases m <;> simp [«negated/2», negS, Mode.name, Erlang.erlang.«-/1_integer», c0, c0']

/-- `negate/1` of a finite decimal reads the rounding mode for a zero, and runs
`context/1` on it with the sign `negS` gives. -/
theorem negate_reach (n : Nat) {E : List (Term × Term)} {P : Nat} {m : Mode} (h : CtxOk E P m .nil)
    (s : Int) (c : Nat) (e : Int) (v : Term) (env env' : Environment) (henv : ctxVal env = .map E)
    (hr : Reach env («context/1» (Dispatcher.ofTable Erlang.program.fun_table n) (dec (negS m s c) c e)) v env') :
    Reach env («negate/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s c e)) v env' := by
  rw [ofTable_succ, «negate/1».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  by_cases c0 : c = 0
  · subst c0
    simp only [Int.natCast_zero, bind_assoc]
    rw [ctx_get_bind]
    refine Reach.get ?_
    rw [henv]
    have kr : ((Option.map Prod.snd (List.find? (fun entry => decide (Term.compareExact
        ((Term.atom "rounding").fuel entry.fst) (Term.atom "rounding") entry.fst = Ordering.eq)) E)).bind
        fun x => some [x]).getD [] = [Term.atom m.name] := by
      have k := ck_round h
      revert k
      dl_maps
      exact id
    simp only [kr, Result.pure_eq_ok, rok_bind]
    cases m <;> simp [negS, Mode.name, Erlang.erlang.«==/2», is_map_dec, update_sign_decP,
      Erlang.erlang.«-/1_integer»] at hr ⊢ <;> exact hr
  · have c0' : (c : Int) ≠ 0 := by omega
    have hs : negS m s c = -s := by simp [negS, c0]
    rw [hs] at hr
    split
    · rename_i heq; simp at heq; omega
    simp only [Erlang.erlang.«-/1_integer», Result.ofExcept_ok, rok_bind, is_map_dec, Result.guard_eq,
      Result.tryWith_ok, update_sign_decP, Term.true]
    exact hr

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
  obtain ⟨s, c, e, P, m, -, hP, rfl, rfl, rfl, hn⟩ := unary_req (fun t => «negated/2» t mode) requires
  simp only [negated_spec, Lynx.Except.ok_bind, rounded_to_spec] at hn
  have hn' := normal_at_spec _ _ _ hn
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «negate_precision:ensures/3», pure_bind]
  apply with_seq (P := P) (m := m) (v := decA (rndL P m (negS m s c) c e))
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.PrecisionLawsTest:-negate_precision:ensures/3-fun-0-/0».call,
      «-negate_precision:ensures/3-fun-0-/1», decimal_tuple, ofExcept_ok_bind]
    obtain ⟨env', hr⟩ :=
      context1_any _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP _ _ _ hn'.1 hn'.2 env henv
    exact ⟨env', negate_reach _ (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) s c e _ env env' henv hr⟩
  · intro env
    refine ⟨env, ?_⟩
    simp only [negated_spec, rounded_to_spec, decimal_tuple, ofExcept_ok_bind, rok_bind, Erlang.erlang.«==/2_self»,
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
