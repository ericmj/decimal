module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import Elixir.Decimal.SqrtLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Common
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.Ctx5
public import DecimalLaws.AnyCtx
public import DecimalLaws.AnyReach
public import DecimalLaws.SqrtCtx
public import DecimalLaws.SqrtAnyCode
public import DecimalLaws.SqrtAnyMath
public import DecimalLaws.SqrtAnyCheck
public import DecimalLaws.SqrtAnyRound

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Under `Context.with/2` with any precision `P` and rounding mode, `sqrt/1` of a
positive representable decimal returns `sqrtVal`, its root rounded half even
whatever the mode (`sqrt_reach_any`), which `rounded_root?/3` accepts
(`sqrtVal_ok`, `sqrt_precision`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SqrtLawsTest

theorem mode_spec {mode : Term}
    (h : mode.isMember [Term.atom "down", Term.atom "half_up", Term.atom "half_even", Term.atom "ceiling",
      Term.atom "floor", Term.atom "half_down", Term.atom "up"] = Term.true) :
    ∃ m : Mode, mode = .atom m.name := by
  cases mode <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
    Term.Compare.compareStep] at h
  rename_i a
  simp only [Term.atom.injEq]
  by_cases h1 : a = "down"
  · subst h1; exact ⟨.down, rfl⟩
  by_cases h2 : a = "half_up"
  · subst h2; exact ⟨.half_up, rfl⟩
  by_cases h3 : a = "half_even"
  · subst h3; exact ⟨.half_even, rfl⟩
  by_cases h4 : a = "ceiling"
  · subst h4; exact ⟨.ceiling, rfl⟩
  by_cases h5 : a = "floor"
  · subst h5; exact ⟨.floor, rfl⟩
  by_cases h6 : a = "half_down"
  · subst h6; exact ⟨.half_down, rfl⟩
  have h7 := h h1 h2 h3 h4 h5 h6
  subst h7; exact ⟨.up, rfl⟩

theorem int_pos_nat {p : Term} (h1 : Erlang.erlang.«is_integer/1» p = .ok Term.true)
    (h2 : Erlang.erlang.«>/2» p (.integer 0) = .ok Term.true) : ∃ P : Nat, 1 ≤ P ∧ p = .integer P := by
  obtain ⟨i, rfl⟩ := is_integer_spec h1
  simp only [cmp_gt] at h2
  have : 0 < i := by
    by_cases q : 0 < i
    · exact q
    · simp [q, boolT] at h2
  exact ⟨i.toNat, by omega, by simp; omega⟩

theorem ctxVal_put (env : Environment) (C : Term) (hC : C ≠ .atom "undefined") :
    ctxVal { env with pdict := Term.mapPut ctxKey C env.pdict } = C := by
  simp only [ctxVal, lookupCtx]
  rw [lookup_mapPut]
  simp only [Option.getD_some]

/-- `Context.with/2` from a fresh process puts the context in the process
dictionary, runs the function with it there and returns what the function
returns. -/
theorem with_reach (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} (h : CtxOk E P m .nil)
    (hP : 1 ≤ P) (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = .map E → ∃ env', Reach env (D.call f #[]) v env') :
    ∃ env', Reach {} (Elixir.Decimal.Context.«with/2» D (.map E) f) v env' := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (.map E) {}
  obtain ⟨env2, h2⟩ := hbody _ (ctxVal_put {} (.map E) (by simp))
  simp only [Elixir.Decimal.Context.«with/2», ck_struct h, hf, Result.ofExcept_ok, Term.true, rguard_true,
    validate_any h hP, rok_bind]
  have after : ∀ (t X : Term) (env : Environment), ∃ env', Reach env
      ((Result.ok t).guard (fun _ => pure X) (fun _ => pure w) >>= fun _8 =>
        Elixir.Process.«put/2» D (Term.atom "$decimal_context") _8 >>= fun _ => pure v) v env' := by
    intro t X env
    simp only [Result.guard_eq, Result.tryWith_ok]
    split
    · obtain ⟨u, hu⟩ := put_reach D ctxKey X env
      exact ⟨_, Reach.bind (Reach.ok _ _) (Reach.bind hu (Reach.ok _ _))⟩
    · obtain ⟨u, hu⟩ := put_reach D ctxKey w env
      exact ⟨_, Reach.bind (Reach.ok _ _) (Reach.bind hu (Reach.ok _ _))⟩
  obtain ⟨env3, h3⟩ := after (w.isMember [Term.atom "false", Term.atom "nil"]) _ env2
  exact ⟨env3, Reach.bind hw (Reach.tryWith h2 h3)⟩

theorem with_seq (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} (h : CtxOk E P m .nil)
    (hP : 1 ≤ P) (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 0) = .ok Term.true) (v : Term)
    (hbody : ∀ env, ctxVal env = .map E → ∃ env', Reach env (D.call f #[]) v env')
    (k : Term → Result Term) (w : Term) (hk : ∀ env, ∃ env', Reach env (k v) w env') :
    Lynx.sequential (Elixir.Decimal.Context.«with/2» D (.map E) f >>= k) = .ok w := by
  obtain ⟨env1, h1⟩ := with_reach D h hP f hf v hbody
  obtain ⟨env2, h2⟩ := hk env1
  exact seq_reach (Reach.bind h1 h2)

/-- The decimal `sqrt/1` returns for `c * 10 ^ e` in a context of precision
`P`: what it passes `sqrt_context/3`, rounded half even when it has a sticky
bit or more than `P` digits. -/
def sqrtVal (P c : Nat) (e : Int) : Term :=
  if (sqrtPreP P c e).2.2 = true ∨ P < ndig (sqrtPreP P c e).1 then
    decA (rndC P .half_even 1 (sqrtPreP P c e).1 (sqrtPreP P c e).2.1 (sqrtPreP P c e).2.2)
  else dec 1 (sqrtPreP P c e).1 (sqrtPreP P c e).2.1

/-- The facts about the root that its rounding and exponent limits need. -/
theorem sqrtP_facts (P c : Nat) (e : Int) (c0 : 1 ≤ c) (hc : c < 10 ^ 34) :
    ((sqrtPreP P c e).2.2 = true → ndig (sqrtPreP P c e).1 = P + 1 ∧
      e / 2 ≤ (sqrtPreP P c e).2.1 + P ∧ (sqrtPreP P c e).2.1 + P ≤ e / 2 + 17 ∧
      Bracket (sqrtPreP P c e).1 (sqrtPreP P c e).2.1 c e) ∧
    ((sqrtPreP P c e).2.2 = false → (sqrtPreP P c e).2.1 = e / 2 ∧ 1 ≤ (sqrtPreP P c e).1 ∧
      ndig (sqrtPreP P c e).1 ≤ 18 ∧ ∃ r : Nat, c * 10 ^ r = (sqrtPreP P c e).1 * (sqrtPreP P c e).1 ∧
        e = 2 * (e / 2) + r) := by
  obtain ⟨r, hr, her, hr1⟩ := sqrtCoef_split c e
  have n35 : ndig (sqrtCoef c e) ≤ 35 := by
    apply ndig_le_of_lt _ _ (by omega)
    rw [hr]
    calc c * 10 ^ r ≤ c * 10 := Nat.mul_le_mul_left _ (by
          rcases (by omega : r = 0 ∨ r = 1) with h | h <;> rw [h] <;> decide)
      _ < 10 ^ 35 := by rw [Nat.pow_succ]; omega
  have hs := sqrtShiftA_eq P c e c0
  have n1 := ndig_pos (sqrtCoef c e)
  constructor
  · intro h
    obtain ⟨nd, hE, br⟩ := sqrtP_sticky P c e c0 h
    refine ⟨nd, by omega, by omega, br⟩
  · intro h
    obtain ⟨hE, sq⟩ := sqrtP_exact P c e h
    have C1 : 1 ≤ (sqrtPreP P c e).1 := by
      apply Nat.pos_of_ne_zero; intro h0
      rw [h0, hr] at sq
      have : 0 < c * 10 ^ r := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      omega
    refine ⟨hE, C1, ?_, r, by rw [sq, hr], her⟩
    apply ndig_le_of_lt _ _ (by omega)
    apply Nat.lt_of_not_le; intro hge
    have := Nat.mul_self_le_mul_self hge
    have h36 : 10 ^ 18 * 10 ^ 18 = 10 ^ 36 := by decide
    rw [sq, hr] at this
    have : c * 10 ^ r < 10 ^ 36 := by
      calc c * 10 ^ r ≤ c * 10 := Nat.mul_le_mul_left _ (by
            rcases (by omega : r = 0 ∨ r = 1) with h | h <;> rw [h] <;> decide)
        _ < 10 ^ 36 := by
          have : (10 : Nat) ^ 36 = 10 ^ 34 * 100 := by decide
          omega
    omega

/-- From a context of precision `P` and any rounding mode without flags,
`sqrt/1` returns `sqrtVal`. -/
theorem sqrt_reach_any (D D' : Dispatcher) (hD : D.inner = some D') {E : List (Term × Term)} {P : Nat}
    {m : Mode} (h : CtxOk E P m .nil) (hP : 1 ≤ P) (c : Nat) (e : Int) (c0 : 1 ≤ c) (hc : c < 10 ^ 34)
    (lo : -6176 ≤ e) (hi : e ≤ 6111) (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env', Reach env («sqrt/1» D (dec 1 c e)) (sqrtVal P c e) env' := by
  obtain ⟨body, hb, hbody⟩ := sqrt_code_any D D' hD c e c0
  obtain ⟨r1, r2⟩ := sqrtP_range P c e c0
  obtain ⟨fT, fF⟩ := sqrtP_facts P c e c0 hc
  rw [hb, ctx_get_bind]
  apply Exists.imp (fun _ hr => Reach.get hr)
  rw [henv, hbody _ P (ck_prec h) (Nat.le_trans (Nat.one_le_pow _ _ (by omega)) r1) r2]
  unfold sqrtVal
  generalize sqrtPreP P c e = pre at fT fF ⊢
  obtain ⟨C, E0, st⟩ := pre
  dsimp only at fT fF ⊢
  have rnd : ∀ b : Bool, P < ndig C →
      -6143 < (rndC P .half_even 1 C E0 b).2.2 + P - 1 → (rndC P .half_even 1 C E0 b).2.2 + P - 1 ≤ 6144 →
      ∃ env', Reach env («sqrt_context/3» D' (dec 1 C E0) (boolT b) (.map E))
        (decA (rndC P .half_even 1 C E0 b)) env' := by
    intro b hC n1 n2
    obtain ⟨PS, hPS, -, k, hk, eq⟩ := sqrt_ctx_rnd D' h hP C E0 b hC n1 n2
    obtain ⟨env', hr⟩ := handle_error_reach D' (G := []) h hP PS.reverse
      (by rcases hPS with rfl | rfl <;> simp [okSig]) (decA (rndC P .half_even 1 C E0 b)) env
    rw [eq]
    exact ⟨env', Reach.bind hr (by rw [hk]; exact Reach.ok _ _)⟩
  cases st
  · obtain ⟨hE, C1, n18, -⟩ := fF rfl
    subst hE
    by_cases big : P < ndig C
    · rw [ite_t (Or.inr big)]
      obtain ⟨-, -, -, hx⟩ := rndC_digits P .half_even 1 C (e / 2) false hP big
      exact rnd false big (by rcases hx with hx | ⟨-, -, hx⟩ <;> rw [hx] <;> omega)
        (by rcases hx with hx | ⟨-, -, hx⟩ <;> rw [hx] <;> omega)
    · rw [ite_f (by simp; omega)]
      have := ndig_pos C
      rw [sqrt_ctx_keep D' h C (e / 2) (by omega) (by omega) (by omega) (by omega)]
      exact ⟨env, Reach.ok _ _⟩
  · obtain ⟨nd, l1, l2, -⟩ := fT rfl
    rw [ite_t (Or.inl rfl)]
    obtain ⟨-, -, -, hx⟩ := rndC_digits P .half_even 1 C E0 true hP (by omega)
    exact rnd true (by omega) (by rcases hx with hx | ⟨-, -, hx⟩ <;> rw [hx, nd] <;> push_cast <;> omega)
      (by rcases hx with hx | ⟨-, -, hx⟩ <;> rw [hx, nd] <;> push_cast <;> omega)

/-- `rounded_root?/3` accepts `sqrtVal`. -/
theorem sqrtVal_ok (P c : Nat) (e : Int) (hP : 1 ≤ P) (c0 : 1 ≤ c) (hc : c < 10 ^ 34) :
    «rounded_root?/3» (sqrtVal P c e) (.tuple #[.integer 1, .integer c, .integer e]) (.integer P) =
      .ok Term.true := by
  obtain ⟨fT, fF⟩ := sqrtP_facts P c e c0 hc
  unfold sqrtVal
  generalize sqrtPreP P c e = pre at fT fF ⊢
  obtain ⟨C, E0, st⟩ := pre
  dsimp only at fT fF ⊢
  cases st
  · obtain ⟨hE, C1, -, r, hx, her⟩ := fF rfl
    subst hE
    by_cases big : P < ndig C
    · rw [ite_t (Or.inr big), rndC_eq P .half_even 1 C (e / 2) hP big]
      obtain ⟨j, hv, q1, ok⟩ := exact_ok P C (e / 2) hP big
      rw [hv]
      exact rr_true P _ (e / 2 + j) c e r 0 j (C * C) hP q1 (by rw [hx]; simp) (by push_cast; omega) ok
    · rw [ite_f (by simp; omega)]
      exact rr_true P C (e / 2) c e r 0 0 (C * C) hP C1 (by rw [hx]; simp) (by push_cast; omega)
        (keep_ok P C (by omega))
  · obtain ⟨nd, -, -, a, b, j, M, hx, hE, lo, hi⟩ := fT rfl
    rw [ite_t (Or.inl rfl)]
    obtain ⟨i, hv, q1, ok⟩ := sticky_ok P C E0 hP nd j M lo hi
    rw [hv]
    exact rr_true P _ (E0 + i) c e a b (j + i) M hP q1 hx (by push_cast; omega) ok

theorem sqrt_precision (x p mode : Term) (requires : «sqrt_precision:requires/3» x p mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_precision:ensures/3» Erlang.program.fun_table depth x p mode) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«sqrt_precision:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨rx, h1⟩, h2⟩, hint⟩, hpos⟩, hmode⟩ := requires
  obtain ⟨s, c, e, -, hc, lo, hi, rfl⟩ := representable_spec rx
  simp only [Erlang.erlang.«element/2»] at h1 h2
  have s1 : s = 1 := by
    by_cases h : s = 1
    · exact h
    · simp [h] at h1
  have c0 : c ≠ 0 := by intro h; subst h; simp at h2
  subst s1
  obtain ⟨P, hP, rfl⟩ := int_pos_nat hint hpos
  obtain ⟨m, rfl⟩ := mode_spec (by simpa using hmode)
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «sqrt_precision:ensures/3», pure_bind]
  apply with_seq (P := P) (m := m) (v := sqrtVal P c e)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hP
  · rfl
  · intro env henv
    simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-sqrt_precision:ensures/3-fun-0-/0».call,
      «-sqrt_precision:ensures/3-fun-0-/1», decimal_tuple, ofExcept_ok_bind]
    exact sqrt_reach_any _ _ (ofTable_inner Erlang.program.fun_table n)
      (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hP c e (by omega) hc lo hi env henv
  · intro env
    refine ⟨env, ?_⟩
    simp only [sqrtVal_ok P c e hP (by omega) hc, Result.ofExcept_ok]
    exact Reach.ok _ _

end DecimalLaws
