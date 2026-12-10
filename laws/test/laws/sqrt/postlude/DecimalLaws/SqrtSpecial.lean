module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SqrtLawsTest
public import Elixir.DecimalLaws
public import Elixir.Integer
public import Erlang.program
public import DecimalLaws.Common
public import DecimalLaws.Ctx5
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.SqrtWith

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The clauses of `Decimal.sqrt/1` before the one that computes a root. A NaN is
returned as is. A negative operand that isn't zero reaches `error/4` with the
invalid operation, which the default context traps (`trap_raises`). A zero gets
half its exponent, rounded down, and `context/1` returns it as is without
flags, and positive infinity is returned as is.
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SqrtLawsTest

theorem sign_spec {s : Term} (h : s.isMember [Term.integer 1, Term.integer (-1)] = Term.true) :
    s = .integer 1 ∨ s = .integer (-1) := by
  cases s <;> simp_all [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
    Term.Compare.compareStep]
  rename_i i
  by_cases h1 : i = 1 <;> simp_all

theorem eq_self_true (a : Term) : Erlang.erlang.«==/2» a a = .ok Term.true := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.true]

theorem bsr_one_int (e : Int) : Erlang.erlang.«bsr/2» (.integer e) (.integer 1) = .ok (.integer (e / 2)) := by
  simp [Erlang.erlang.«bsr/2», Int.shiftRight_eq_div_pow]

theorem floor_div_two (e : Int) :
    Elixir.Integer.«floor_div/2» (.integer e) (.integer 2) = .ok (.integer (e / 2)) := by
  have r : Erlang.erlang.«rem/2» (.integer e) (.integer 2) = .ok (.integer (e.tmod 2)) := by
    simp [Erlang.erlang.«rem/2»]
  have d : Erlang.erlang.«div/2» (.integer e) (.integer 2) = .ok (.integer (e.tdiv 2)) := by
    simp [Erlang.erlang.«div/2»]
  have q := @Int.tdiv_eq_ediv e 2
  simp only [Elixir.Integer.«floor_div/2», cmp_lt, r, d, cmp_ne, Lynx.Except.ok_bind]
  by_cases h : e < 0
  · by_cases h2 : e.tmod 2 = 0
    · have h3 : (2 : Int) ∣ e := Int.dvd_iff_tmod_eq_zero.mpr h2
      simp [h, h2, h3, Erlang.erlang.«xor/2», boolT, Lynx.Except.andAlso] at q ⊢
      exact q
    · have h3 : ¬ (2 : Int) ∣ e := fun h3 => h2 (Int.dvd_iff_tmod_eq_zero.mp h3)
      have h4 : ¬ 0 ≤ e := by omega
      have hs : Int.sign 2 = 1 := rfl
      simp [h, h2, h3, h4, hs, Erlang.erlang.«xor/2», boolT, Lynx.Except.andAlso] at q ⊢
      omega
  · simp [h, Erlang.erlang.«xor/2», boolT, Lynx.Except.andAlso]
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)

/-- `context/1` from the default context without flags returns a zero whose
exponent is from etiny to emax as is and leaves no flags. -/
theorem context_zero_records (m : Nat) (s e : Int) (h1 : -6176 ≤ e) (h2 : e ≤ 6144) (env : Environment)
    (henv : ctxVal env = ctxF .nil) :
    Records («context/1» (Dispatcher.ofTable Erlang.program.fun_table m) (dec s 0 e)) env (dec s 0 e) .nil := by
  refine ⟨env, ?_, henv⟩
  simp only [«context/1», «context/2», «context/3»]
  rw [ctx_get_bind]
  refine Reach.get ?_
  rw [henv]
  simp only [«context/4», ctx_keys_struct, «context/5», dec_keys_coef, Term.atom.injEq, String.reduceEq,
    imp_self, reduceCtorEq, false_and, and_false, forall_const,
    exponent_limits_zero s e _ _ _ _ h1 h2, ofExcept_ok_bind]
  have hm : «merge_signals/3» Term.nil Term.nil Term.nil = .ok Term.nil := by simp [«merge_signals/3»]
  simp only [hm, ofExcept_ok_bind, «handle_error/4»]
  exact Reach.ok _ _

theorem sqrt_zero (s : Term) (e : Term) (requires : «sqrt_zero:requires/2» s e = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_zero:ensures/2» Erlang.program.fun_table depth s e) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«sqrt_zero:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨t, c, e0, -, -, lo, hi, heq⟩ := representable_spec requires.2
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at heq
  obtain ⟨rfl, hc, rfl⟩ := heq
  have c0 : (c : Int) = 0 := by
    simp only [Term.integer.injEq] at hc; omega
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «sqrt_zero:ensures/2», pure_bind]
  suffices h : ∃ env', Reach {} _ Term.true env' by
    obtain ⟨env', h⟩ := h
    exact seq_reach h
  apply flags_after_then {} (n + 2) _ (dec t 0 (e0 / 2)) .nil .nil (hs := sort_nil)
  case hbody =>
    intro env henv
    simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-sqrt_zero:ensures/2-fun-0-/0».call,
      «-sqrt_zero:ensures/2-fun-0-/2», decimal_tuple, Result.ofExcept_ok, rok_bind]
    rw [ofTable_succ, «sqrt/1».eq_def]
    dsimp only [Dispatcher.step]
    dl_maps
    simp only [bsr_one_int, is_map_dec, Result.ofExcept_ok, rok_bind, rguard_true, Term.true, update_exp_dec]
    exact context_zero_records n t (e0 / 2) (by omega) (by omega) env henv
  case hk =>
    intro env
    refine ⟨env, ?_⟩
    simp only [floor_div_two, decimal_tuple, Result.ofExcept_ok, rok_bind, eq_self_true]
    exact Reach.ok _ _

theorem sqrt_infinity :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_infinity:ensures/0» Erlang.program.fun_table depth) =
        Lynx.Outcome.ok Lynx.Term.true := by
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «sqrt_infinity:ensures/0», pure_bind]
  suffices h : ∃ env', Reach {} _ Term.true env' by
    obtain ⟨env', h⟩ := h
    exact seq_reach h
  apply flags_after_then {} (n + 2) _
    (.map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "exp", .integer 0), (.atom "sign", .integer 1),
      (.atom "coef", .atom "inf")]) .nil .nil (hs := sort_nil)
  case hbody =>
    intro env henv
    simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-sqrt_infinity:ensures/0-fun-0-/0».call,
      «-sqrt_infinity:ensures/0-fun-0-/0», «infinity/1», Result.ofExcept_ok, rok_bind, Lynx.Except.pure_eq_ok]
    rw [ofTable_succ, «sqrt/1».eq_def]
    dsimp only [Dispatcher.step]
    dl_maps
    split
    · rename_i h; simp at h
    · exact records_ok env _ henv
  case hk =>
    intro env
    refine ⟨env, ?_⟩
    simp only [«infinity/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok, rok_bind, eq_self_true]
    exact Reach.ok _ _

theorem trapped_sqrt_negative (x : Term) (requires : «trapped_sqrt_negative:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «trapped_sqrt_negative:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«trapped_sqrt_negative:requires/1», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨fx, hs⟩, hc⟩ := requires
  obtain ⟨t, c, e0, -, rfl⟩ := finite_spec fx
  simp [Erlang.erlang.«element/2», cmp_ne, cmp_eq, boolT] at hs hc
  subst hs
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «trapped_sqrt_negative:ensures/1», pure_bind]
  suffices h : ∃ env', Reach {} _ Term.true env' by
    obtain ⟨env', h⟩ := h
    exact seq_reach h
  apply trapped_then {} (n + 2) _ "invalid_operation"
  case hbody =>
    intro env henv
    simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-trapped_sqrt_negative:ensures/1-fun-0-/0».call,
      «-trapped_sqrt_negative:ensures/1-fun-0-/1», decimal_tuple, Result.ofExcept_ok, rok_bind]
    rw [ofTable_succ, «sqrt/1».eq_def]
    dsimp only [Dispatcher.step]
    dl_maps
    split
    · rename_i h; simp at h; omega
    · exact trap_raises _ (Or.inl rfl) _ _ env henv _ rfl
  case hk =>
    intro env
    simp only [Result.andAlso_eq]
    refine reach_bind_ex (reach_ofExcept env _ Term.true (eq_self_true _)) ?_
    simp only [Term.true]
    apply trapped_then env (n + 2) _ "invalid_operation"
    case hbody =>
      intro env henv
      simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-trapped_sqrt_negative:ensures/1-fun-1-/0».call,
        «-trapped_sqrt_negative:ensures/1-fun-1-/0», «infinity/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok,
        rok_bind]
      rw [ofTable_succ, «sqrt/1».eq_def]
      dsimp only [Dispatcher.step]
      dl_maps
      exact trap_raises _ (Or.inl rfl) _ _ env henv _ rfl
    case hk =>
      intro env
      exact ⟨env, reach_ofExcept env _ Term.true (eq_self_true _)⟩

theorem sqrt_nan (s : Term) (requires : «sqrt_nan:requires/1» s = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_nan:ensures/1» Erlang.program.fun_table depth s) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«sqrt_nan:requires/1», Except.ok.injEq] at requires
  have hs := sign_spec requires
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «sqrt_nan:ensures/1», pure_bind]
  suffices h : ∃ env', Reach {} _ Term.true env' by
    obtain ⟨env', h⟩ := h
    exact seq_reach h
  rcases hs with rfl | rfl
  all_goals
    apply flags_after_then {} (n + 2) _ _ .nil .nil (hs := sort_nil)
    case hbody =>
      intro env henv
      simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-sqrt_nan:ensures/1-fun-0-/0».call,
        «-sqrt_nan:ensures/1-fun-0-/1», «nan/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok, rok_bind]
      rw [ofTable_succ, «sqrt/1».eq_def]
      dsimp only [Dispatcher.step]
      dl_maps
      exact records_ok env _ henv
    case hk =>
      intro env
      refine ⟨env, ?_⟩
      simp only [«nan/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok, rok_bind, eq_self_true]
      exact Reach.ok _ _

theorem untrapped_sqrt_negative (x : Term)
    (requires : «untrapped_sqrt_negative:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «untrapped_sqrt_negative:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«untrapped_sqrt_negative:requires/1», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨fx, hs⟩, hc⟩ := requires
  obtain ⟨t, c, e0, -, rfl⟩ := finite_spec fx
  simp [Erlang.erlang.«element/2», cmp_ne, cmp_eq, boolT] at hs hc
  subst hs
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «untrapped_sqrt_negative:ensures/1», pure_bind]
  suffices h : ∃ env', Reach {} _ Term.true env' by
    obtain ⟨env', h⟩ := h
    exact seq_reach h
  apply untrapped_then {} (n + 2) _ _ (.list [.atom "invalid_operation"]) _ (hs := sort_one _)
  case hbody =>
    intro env E hE henv
    simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-untrapped_sqrt_negative:ensures/1-fun-0-/0».call,
      «-untrapped_sqrt_negative:ensures/1-fun-0-/1», decimal_tuple, Result.ofExcept_ok, rok_bind]
    rw [ofTable_succ, «sqrt/1».eq_def]
    dsimp only [Dispatcher.step]
    dl_maps
    split
    · rename_i h; simp at h; omega
    · exact signal_leaves _ hE _ _ _ env henv _ rfl
  case hk =>
    intro env
    simp only [«nan/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok, rok_bind, Result.andAlso_eq]
    refine reach_bind_ex (reach_ofExcept env _ Term.true (by rfl)) ?_
    simp only [Term.true]
    apply untrapped_then env (n + 2) _ _ (.list [.atom "invalid_operation"]) _ (hs := sort_one _)
    case hbody =>
      intro env E hE henv
      simp only [Erlang.program.«Elixir.Decimal.SqrtLawsTest:-untrapped_sqrt_negative:ensures/1-fun-1-/0».call,
        «-untrapped_sqrt_negative:ensures/1-fun-1-/0», «infinity/1», Lynx.Except.pure_eq_ok, Result.ofExcept_ok,
        rok_bind]
      rw [ofTable_succ, «sqrt/1».eq_def]
      dsimp only [Dispatcher.step]
      dl_maps
      exact signal_leaves _ hE _ _ _ env henv _ rfl
    case hk =>
      intro env
      exact ⟨env, reach_ofExcept env _ Term.true (by rfl)⟩

end DecimalLaws
