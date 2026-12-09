module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx5
public import DecimalLaws.DivRound
public import DecimalLaws.AnyReach
public import DecimalLaws.SqrtWith
public import DecimalLaws.SqrtMath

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

theorem ctx4_ctxF (D : Dispatcher) (x sig st F : Term) :
    «context/4» D x sig st (ctxF F) = «context/5» D x sig st (ctxF F) (.atom "nil") := by
  simp only [«context/4», ctx_keys_struct]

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
  rw [hbody _ (ctx_keys_precision _), ctx4_ctxF, show (Term.nil : Term) = atoms [] from rfl]
  unfold sqrtQE
  cases hbool : (sqrtPre c e).2.2
  · obtain ⟨Q1, hn, hE⟩ := fF hbool
    simp only [boolT_false, Bool.false_eq_true, ite_false]
    exact ctx5_writes D' 1 _ _ [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩) hn (by omega)
      (by omega) G
  · obtain ⟨hn, l, h⟩ := fT hbool
    simp only [ite_true]
    exact ctx5_round D' 1 _ _ [] (Or.inl rfl) true (.atom "nil") (Or.inl ⟨rfl, hn.symm⟩) l h G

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
theorem ctx4_round_records (D : Dispatcher) (C : Nat) (E0 : Int) (nd : ndig C = 35) (h1 : -6176 ≤ E0)
    (h2 : E0 ≤ 6109) (env : Environment) :
    Records («context/4» D (dec 1 C E0) .nil (boolT true) (ctxF .nil)) env (dec 1 (rq C) (E0 + 1 + rc C))
      (atoms ["inexact", "rounded"]) := by
  have c0 : C ≠ 0 := by intro h; subst h; simp [ndig] at nd
  have hC : 10 ^ 34 ≤ C := by have := ndig_le C (by omega); rw [nd] at this; exact this
  have hq := rq_pos C hC
  have rc01 : rc C = 0 ∨ rc C = 1 := by unfold rc; split <;> simp
  have hx := exponent_limits_mid 1 (rq C) (E0 + 1 + rc C) 34 .nil (dec 1 C E0) (boolT true) (by omega)
    (by omega) (by omega)
  have hp := precision_35 1 C E0 (.atom "nil") (Or.inl ⟨rfl, nd.symm⟩) true
  have rs : rsig C true = ["inexact", "rounded"] := by simp [rsig]
  rw [rs] at hp
  have hm : «merge_signals/3» Term.nil (atoms ["inexact", "rounded"]) (atoms []) =
      .ok (atoms ["rounded", "inexact"]) := by
    simp [«merge_signals/3», Lynx.Except.guard_ok, eq_cons_nil, Erlang.lists.«reverse/1», atoms]
  have hr := handle_error_sqrt D (dec 1 (rq C) (E0 + 1 + rc C)) env
  refine ⟨_, ?_, ctxVal_put_d env _⟩
  simp only [boolT_true] at hp hx
  simp only [ctx4_ctxF, «context/5», ctx_keys_struct, boolT_true, ctx_keys_precision, ctx_keys_rounding,
    Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx, hm]
  rw [show ctxF .nil = ctxF (atoms []) from rfl]
  exact Reach.bind hr (Reach.ok _ _)

/-- An exact root that fits the default context comes back as is. -/
theorem ctx4_exact_ok (D : Dispatcher) (c : Nat) (e : Int) (F : Term) (c0 : c ≠ 0) (hn : ndig c ≤ 34)
    (lo : -6143 ≤ e + ndig c - 1) (hi : e + ndig c - 1 ≤ 6144) :
    «context/4» D (dec 1 c e) .nil (boolT false) (ctxF F) = .ok (dec 1 c e) := by
  have c0' : (c : Int) ≠ 0 := by omega
  simp only [ctx4_ctxF, «context/5», ctx_keys_struct, boolT_false, dec_keys_coef,
    Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
  split
  · rename_i heq; simp at heq; omega
  · simp only [dec_keys3, ctx_keys_struct, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
      coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
      ctx_keys_precision, ctx_keys_emax, ctx_keys_emin, ctx_keys_rounding, Result.pure_eq_ok, cmp_le,
      above_emax_int, below_emin_int, not_bool, rand_bool]
    have cond : (decide ((ndig c : Int) ≤ 34) && !decide (6144 < e + ndig c - 1) &&
        !decide (e + ndig c - 1 < -6143)) = true := by simp; omega
    rw [cond]
    rfl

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
    rw [ctx4_exact_ok D' _ _ _ (by omega) hn (by omega) (by omega)]
    exact records_ok env _ henv
  · obtain ⟨hn, l, h⟩ := fT hbool
    simp only [ite_true]
    exact ctx4_round_records D' _ _ hn l h env

end DecimalLaws
