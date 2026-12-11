module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx5
public import DecimalLaws.DivRound
public import DecimalLaws.AnyReach
public import DecimalLaws.SqrtWith
public import DecimalLaws.SqrtMath
public import DecimalLaws.SqrtCtx

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`Decimal.sqrt/1` on a positive representable decimal in the default context
returns `sqrtQE` from any default context (`sqrt_writes`), and from one
without flags it leaves no flags for an exact root and `:inexact` and
`:rounded` for a rounded one (`sqrt_records`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem ctxF_ok (F : Term) : CtxOk (Term.mapPut (.atom "flags") F ctxEntries) 34 .half_up F :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Rounding a 35-digit root with a sticky bit half even to 34 digits rounds
it as `rq` and `rc` do. -/
theorem rndC_35 (C : Nat) (E0 : Int) (nd : ndig C = 35) :
    rndC 34 .half_even 1 C E0 true = (1, rq C, E0 + 1 + rc C) := by
  have inc : ∀ k g : Nat, incC .half_even 1 k g true = decide (5 ≤ g) := by
    intro k g
    unfold incC
    by_cases g5 : g = 5
    · simp [g5]
    · simp only [g5, ite_false]; apply Bool.eq_iff_iff.mpr; simp; omega
  unfold rndC qC rq rc rinc
  rw [nd]
  simp only [show 35 - 34 = 1 from rfl, Nat.sub_self, Nat.pow_zero, Nat.pow_one, Nat.div_one, Bool.true_or, inc]
  by_cases top : C / 10 + (if 5 ≤ C % 10 then 1 else 0) = 10 ^ 34
  · simp only [decide_eq_true_eq, top, ite_true]
    congr 2 <;> push_cast <;> omega
  · simp only [decide_eq_true_eq, top, ite_false]
    congr 2 <;> push_cast <;> omega

/-- The facts about the scaled root that rounding it in the default context
needs. -/
theorem sqrtPre_facts (c : Nat) (e : Int) (c0 : 1 ≤ c) (hc : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e ≤ 6111) :
    ((sqrtPre c e).2.2 = true → ndig (sqrtPre c e).1 = 35 ∧ -6176 ≤ (sqrtPre c e).2.1 ∧
      (sqrtPre c e).2.1 ≤ 6109) ∧
    ((sqrtPre c e).2.2 = false → 1 ≤ (sqrtPre c e).1 ∧ ndig (sqrtPre c e).1 ≤ 34 ∧
      (sqrtPre c e).2.1 = e / 2) := by
  obtain ⟨s1, s2, n1, n2⟩ := sqrt_shift_range c e c0 hc
  obtain ⟨Rlo, Rhi⟩ := sqrtR_range _ (sqrtN_lo c e c0 hc) n2
  obtain ⟨⟨Q1, Q34, -⟩, -⟩ := sqrtQE_good c e c0 hc
  unfold sqrtQE at Q1 Q34
  by_cases ex : Nat.sqrt (sqrtN c e) * Nat.sqrt (sqrtN c e) = sqrtN c e
  · have hp : sqrtPre c e = (Nat.sqrt (sqrtN c e) / 10 ^ sqrtShift c e, e / 2, false) := by
      simp [sqrtPre, sqrtPre6, ex]
    rw [hp] at Q1 Q34 ⊢
    simp only [Bool.false_eq_true, ite_false] at Q1 Q34
    dsimp only
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨Q1, ndig_le_of_lt _ 34 (by omega) Q34, rfl⟩⟩
  · have hp : sqrtPre c e = (Nat.sqrt (sqrtN c e), e / 2 - sqrtShift c e, true) := by
      simp [sqrtPre, sqrtPre6, ex]
    rw [hp]
    dsimp only
    refine ⟨fun _ => ⟨ndig_eq _ 35 (by omega) Rlo Rhi, by omega, by omega⟩, fun h => absurd h (by decide)⟩

/-- From any default context, `sqrt/1` returns `sqrtQE`. -/
theorem sqrt_writes (D D' : Dispatcher) (hD : D.inner = some D') (c : Nat) (e : Int) (c0 : 1 ≤ c)
    (hc : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e ≤ 6111) :
    Writes («sqrt/1» D (dec 1 c e)) (dec 1 (sqrtQE c e).1 (sqrtQE c e).2) := by
  obtain ⟨body, hb, hbody⟩ := sqrt_code D D' hD c e c0 hc
  obtain ⟨fT, fF⟩ := sqrtPre_facts c e c0 hc lo hi
  rw [hb]
  apply writes_ctx_get
  intro G
  rw [hbody _ (ctx_keys_precision _)]
  unfold sqrtQE
  cases hbool : (sqrtPre c e).2.2
  · obtain ⟨Q1, hn, hE⟩ := fF hbool
    simp only [Bool.false_eq_true, ite_false]
    have := ndig_pos (sqrtPre c e).1
    rw [ctxF, sqrt_ctx_keep D' (ctxF_ok _) (sqrtPre c e).1 (sqrtPre c e).2.1 (by omega) hn (by omega) (by omega)]
    exact writes_ok _
  · obtain ⟨hn, l, h⟩ := fT hbool
    simp only [ite_true]
    have rc01 : rc (sqrtPre c e).1 = 0 ∨ rc (sqrtPre c e).1 = 1 := by unfold rc; split <;> simp
    obtain ⟨PS, -, hPS, k, hk, eq⟩ := sqrt_ctx_rnd D' (ctxF_ok (atoms G)) (by omega) (sqrtPre c e).1
      (sqrtPre c e).2.1 true (by omega) (by rw [rndC_35 _ _ hn]; dsimp only; omega)
      (by rw [rndC_35 _ _ hn]; dsimp only; omega)
    rw [ctxF, eq, hPS rfl, rndC_35 _ _ hn]
    exact handle_error_finish D' _ G (by simp [okSigs, okSig]) _ k (hk _)

theorem ctx_set_reach_F (D : Dispatcher) (G : List String) (env : Environment) :
    Reach env (Elixir.Decimal.Context.«set/1» D (ctxF (atoms G))) (.atom "ok")
      { env with pdict := Term.mapPut ctxKey (ctxF (atoms G)) env.pdict } := by
  obtain ⟨w, hw⟩ := put_reach D ctxKey (ctxF (atoms G)) env
  simp only [Elixir.Decimal.Context.«set/1», ctx_keys_struct, validate_ctx G, Result.ofExcept_ok, rok_bind]
  exact Reach.bind hw (Reach.ok _ _)

/-- `:rounded` and `:inexact` recorded in a default context without flags. -/
theorem handle_error_sqrt (D : Dispatcher) (R : Term) (env : Environment) :
    Reach env («handle_error/4» D (atoms ["rounded", "inexact"]) (.atom "nil") R (ctxF (atoms [])))
      (.tuple #[.atom "ok", R])
      { env with pdict := Term.mapPut ctxKey (ctxF (atoms ["inexact", "rounded"])) env.pdict } := by
  have rs := record_signals_ok ["rounded", "inexact"] [] (by simp [okSig])
  have hr : recF ["rounded", "inexact"] [] = ["inexact", "rounded"] := rfl
  rw [hr] at rs
  have hn : Erlang.erlang.«=/=/2» (atoms ["inexact", "rounded"]) (atoms []) = .ok Term.true := by
    rw [atoms_cons, atoms_nil]
    exact ne_exact_cons_nil _ _
  rw [atoms_cons] at rs ⊢
  simp only [«handle_error/4», «do_handle_error/4», Erlang.erlang.«is_list/1», Result.guard_eq,
    Result.tryWith_ok, isMember_ctx, Result.ofExcept_ok, ctx_keys_flags, rs, Term.true, Term.false,
    Term.atom.injEq, String.reduceEq, reduceCtorEq, imp_self, pure_bind, rok_bind, hn, is_map_ctx, update_ctx,
    bind_assoc]
  exact Reach.bind (ctx_set_reach_F D _ env) (Reach.ok _ _)

/-- A rounded root in the default context without flags leaves `:inexact` and
`:rounded`. -/
theorem sqrt_ctx_records (D : Dispatcher) (C : Nat) (E0 : Int) (nd : ndig C = 35) (h1 : -6176 ≤ E0)
    (h2 : E0 ≤ 6109) (env : Environment) :
    Records («sqrt_context/3» D (dec 1 C E0) (boolT true) (ctxF .nil)) env (dec 1 (rq C) (E0 + 1 + rc C))
      (atoms ["inexact", "rounded"]) := by
  have rc01 : rc C = 0 ∨ rc C = 1 := by unfold rc; split <;> simp
  obtain ⟨PS, -, hPS, k, hk, eq⟩ := sqrt_ctx_rnd D (ctxF_ok .nil) (by omega) C E0 true (by omega)
    (by rw [rndC_35 _ _ nd]; dsimp only; omega) (by rw [rndC_35 _ _ nd]; dsimp only; omega)
  have hr := handle_error_sqrt D (dec 1 (rq C) (E0 + 1 + rc C)) env
  refine ⟨_, ?_, ctxVal_put_d env _⟩
  rw [ctxF, eq, hPS rfl, rndC_35 _ _ nd]
  exact Reach.bind hr (by rw [hk]; exact Reach.ok _ _)

/-- From the default context without flags, `sqrt/1` returns `sqrtQE` and
leaves no flags for an exact root and `:inexact` and `:rounded` otherwise. -/
theorem sqrt_records (D D' : Dispatcher) (hD : D.inner = some D') (c : Nat) (e : Int) (c0 : 1 ≤ c)
    (hc : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e ≤ 6111) (env : Environment) (henv : ctxVal env = ctxF .nil) :
    Records («sqrt/1» D (dec 1 c e)) env (dec 1 (sqrtQE c e).1 (sqrtQE c e).2)
      (if (sqrtPre c e).2.2 then atoms ["inexact", "rounded"] else .nil) := by
  obtain ⟨body, hb, hbody⟩ := sqrt_code D D' hD c e c0 hc
  obtain ⟨fT, fF⟩ := sqrtPre_facts c e c0 hc lo hi
  rw [hb, ctx_get_bind]
  suffices h : Records (body (ctxF .nil)) env (dec 1 (sqrtQE c e).1 (sqrtQE c e).2)
      (if (sqrtPre c e).2.2 then atoms ["inexact", "rounded"] else .nil) by
    obtain ⟨env1, h1, h2⟩ := h
    refine ⟨env1, Reach.get ?_, h2⟩
    rw [henv]; exact h1
  rw [hbody _ (ctx_keys_precision _)]
  unfold sqrtQE
  cases hbool : (sqrtPre c e).2.2
  · obtain ⟨Q1, hn, hE⟩ := fF hbool
    simp only [Bool.false_eq_true, ite_false]
    have := ndig_pos (sqrtPre c e).1
    rw [ctxF, sqrt_ctx_keep D' (ctxF_ok _) (sqrtPre c e).1 (sqrtPre c e).2.1 (by omega) hn (by omega) (by omega)]
    exact records_ok env _ henv
  · obtain ⟨hn, l, h⟩ := fT hbool
    simp only [ite_true]
    exact sqrt_ctx_records D' _ _ hn l h env

end DecimalLaws
