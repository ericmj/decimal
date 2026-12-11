module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.Context
public import Elixir.Decimal.RangeLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Finite
public import DecimalLaws.RangeLaws
public import DecimalLaws.RangeDivCode
public import DecimalLaws.RangeDivFit

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Two finite decimals with a nonzero divisor, under a context with a precision
`P` of at least 1, any rounding mode, emax at least 0, emin at most 0 and no
traps, whose integer quotient is below `10 ^ P`. `div_int/2` returns `fit_in/2`
of that quotient with exponent 0 and leaves its flags (`div_int_runs`,
`div_int_in_any_context`): the quotient overflows when its adjusted exponent is
above emax. `rem/2` returns `fitVA` of the remainder at the smaller exponent of
the operands and leaves its flags (`rem_runs`). `div_rem/2` returns both, and
leaves the flags of both, sorted and each once (`div_rem_runs`), which is what
`div_int/2` and `rem/2` leave run apart (`div_rem_in_any_context`).
`integer_quotient/2` is `quotP` (`integer_quotient_spec`).
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.RangeLawsTest

theorem integer_quotient_spec (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (hB0 : 0 < B) :
    «integer_quotient/2» (.tuple #[.integer s1, .integer A, .integer e1])
      (.tuple #[.integer s2, .integer B, .integer e2]) = .ok (.integer (quotP A B e1 e2 : Nat)) := by
  rw [«integer_quotient/2»]
  have p1 : e1 - min e1 e2 = (((e1 - min e1 e2).toNat : Nat) : Int) := by omega
  have p2 : e2 - min e1 e2 = (((e2 - min e1 e2).toNat : Nat) : Int) := by omega
  simp only [min_int, Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
  rw [p1, p2, test_pow10, test_pow10]
  have c1 : (A : Int) * 10 ^ (e1 - min e1 e2).toNat = ((A * 10 ^ (e1 - min e1 e2).toNat : Nat) : Int) := by simp
  have c2 : (B : Int) * 10 ^ (e2 - min e1 e2).toNat = ((B * 10 ^ (e2 - min e1 e2).toNat : Nat) : Int) := by simp
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», c1, c2]
  rw [div_nat _ _ (Nat.ne_of_gt (Nat.mul_pos hB0 (pow_posP _)))]
  rfl

theorem quotient_fits_spec (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (hB0 : 0 < B) (P : Nat)
    (m : Mode) (emax emin : Int)
    (h : «quotient_fits_in?/3» (.tuple #[.integer s1, .integer A, .integer e1])
      (.tuple #[.integer s2, .integer B, .integer e2])
      (.tuple #[.integer P, .atom m.name, .integer emax, .integer emin]) =
        .ok Term.true) :
    quotP A B e1 e2 < 10 ^ P := by
  simp only [«quotient_fits_in?/3», integer_quotient_spec s1 A e1 s2 B e2 hB0, Lynx.Except.ok_bind, test_pow10,
    cmp_lt] at h
  by_cases q : quotP A B e1 e2 < 10 ^ P
  · exact q
  · exfalso
    have : ¬ ((quotP A B e1 e2 : Nat) : Int) < 10 ^ P := by exact_mod_cast q
    simp [this, boolT, Term.true] at h

theorem div_int_expected_in_spec (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (hB0 : 0 < B)
    (ctx : Term) :
    «div_int_expected_in/3» (.tuple #[.integer s1, .integer A, .integer e1])
        (.tuple #[.integer s2, .integer B, .integer e2]) ctx =
      «fit_in/2» (.tuple #[.integer (s1 * s2), .integer (quotP A B e1 e2 : Nat), .integer 0]) ctx := by
  simp [«div_int_expected_in/3», integer_quotient_spec s1 A e1 s2 B e2 hB0]

/-- The requirements of the laws on `div_int/2` and `div_rem/2`. -/
theorem div_any_req {x y ctx : Term}
    (h : «div_int_in_any_context:requires/3» x y ctx = .ok Term.true) :
    ∃ (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (P : Nat) (m : Mode) (emax emin : Int),
      (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ 0 < B ∧ 1 ≤ P ∧ emin ≤ 0 ∧ 0 ≤ emax ∧
      quotP A B e1 e2 < 10 ^ P ∧ x = .tuple #[.integer s1, .integer A, .integer e1] ∧
      y = .tuple #[.integer s2, .integer B, .integer e2] ∧
      ctx = .tuple #[.integer P, .atom m.name, .integer emax, .integer emin] := by
  simp only [«div_int_in_any_context:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨⟨⟨fx, fy⟩, hy⟩, hc⟩, hq⟩ := h
  obtain ⟨s1, A, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, B, e2, hs2, rfl⟩ := finite_spec fy
  obtain ⟨P, m, emax, emin, hP, hmin, hmax, rfl⟩ := context_spec hc
  simp only [Erlang.erlang.«element/2»] at hy
  have hB0 : 0 < B := by
    have b0 : B ≠ 0 := by intro h; subst h; simp at hy
    omega
  exact ⟨s1, A, e1, s2, B, e2, P, m, emax, emin, hs1, hs2, hB0, hP, hmin, hmax,
    quotient_fits_spec s1 A e1 s2 B e2 hB0 P m emax emin hq, rfl, rfl, rfl⟩

/-- `in_any_context/2` from any process dictionary returns what its function
returns, paired with the flags it leaves, sorted. -/
theorem in_any_context_reach_from (env0 : Environment) (n P : Nat) (m : Mode) (emax emin : Int) (hP : 1 ≤ P)
    (hle : emin ≤ emax) (f v : Term) (FL : List String)
    (hbody : ∀ env, ctxVal env = .map (anyE P m emax emin) → ∃ env1 E1 G,
      Reach env ((Dispatcher.ofTable Erlang.program.fun_table n).call f #[]) v env1 ∧ ctxVal env1 = .map E1 ∧
        CtxR E1 P m emax emin [] (atoms G) ∧ Erlang.lists.«sort/1» (atoms G) = .ok (atoms FL)) :
    ∃ env', Reach env0 («in_any_context/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
      (.tuple #[.integer P, .atom m.name, .integer emax, .integer emin]) f) (.tuple #[v, atoms FL]) env' := by
  simp only [«in_any_context/2», pure_bind]
  apply with_reach_r env0 _ (anyE_ok P m emax emin) hP hle _ rfl
  intro env henv
  obtain ⟨env1, E1, G, h1, he1, hE1, hs⟩ := hbody env henv
  refine ⟨env1, ?_⟩
  simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-in_any_context/2-fun-0-/0».call,
    «-in_any_context/2-fun-0-/1»]
  refine Reach.bind h1 ?_
  rw [bind_assoc, ctx_get_bind]
  refine Reach.get ?_
  rw [he1]
  have hk : Term.getMapKeys [.atom "flags"] (.map E1) = [atoms G] := gmk (by simp [List.mapM_cons, hE1.flags])
  simp only [rok_bind, hk, hs, Result.ofExcept_ok, pure_bind]
  exact Reach.ok _ _

/-- A quotient below `10 ^ P` with exponent 0 is never subnormal: it is kept, or
it overflows. -/
theorem fitQ_spec (P : Nat) (m : Mode) (emax emin s : Int) (Q : Nat) (hP : 1 ≤ P) (hmax : 0 ≤ emax)
    (hmin : emin ≤ 0) (hQ : Q < 10 ^ P) :
    fitVA P m emax emin s Q 0 = (if Q = 0 then dec s 0 0 else if emax < (ndig Q : Int) - 1 then ovV P m emax s
      else dec s Q 0) ∧
    fitFA P m emax emin s Q 0 = (if Q ≠ 0 ∧ emax < (ndig Q : Int) - 1 then ["inexact", "overflow", "rounded"]
      else []) := by
  have hn := ndig_le_of_lt Q P hP hQ
  have hp := ndig_pos Q
  by_cases z : Q = 0
  · subst z
    have a : ¬ emax < 0 := by omega
    have b : ¬ (0 : Int) < emin - P + 1 := by omega
    simp [fitVA, fitFA, a, b]
  · have r : rndL P m s Q 0 = (s, Q, 0) := by unfold rndL; rw [ite_f (by omega)]
    have lo : ¬ (0 : Int) + ndig Q - 1 < emin := by omega
    have adj : adjL P m s Q 0 = (ndig Q : Int) - 1 := by unfold adjL; rw [r]; simp
    have hm : Q % 10 ^ (ndig Q - P) = 0 := by rw [show ndig Q - P = 0 by omega]; simp [Nat.mod_one]
    refine ⟨?_, ?_⟩
    · simp only [fitVA, z, ite_false, lo, adj, r, decA]
    · simp only [fitFA, z, ite_false, lo, adj, hm, show ¬ P < ndig Q by omega, ne_eq, not_true_eq_false,
        not_false_eq_true, true_and]

/-- The flags `fitFA` lists are in sorted order. -/
theorem canon_fitFA (P : Nat) (m : Mode) (emax emin s : Int) (X : Nat) (e : Int) :
    canon (fitFA P m emax emin s X e) = fitFA P m emax emin s X e := by
  unfold fitFA
  repeat' split
  all_goals rfl

theorem usort_canon (L : List String) (hL : L = [] ∨ L = ["inexact", "overflow", "rounded"]) (P : Nat) (m : Mode)
    (emax emin s : Int) (X : Nat) (e : Int) :
    Erlang.lists.«usort/1» (atoms (L ++ fitFA P m emax emin s X e)) =
      .ok (atoms (canon (L ++ fitFA P m emax emin s X e))) := by
  rcases hL with rfl | rfl <;> unfold fitFA <;> repeat' split
  all_goals rfl

theorem div_int_runs (n : Nat) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (P : Nat) (m : Mode)
    (emax emin : Int) (hsign : s1 * s2 = qSignP s1 s2) (hB0 : 0 < B) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (fits : quotP A B e1 e2 < 10 ^ P) (env : Environment) (henv : ctxVal env = .map (anyE P m emax emin)) :
    ∃ env1 E1 G, Reach env («div_int/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 A e1)
        (dec s2 B e2)) (fitVA P m emax emin (s1 * s2) (quotP A B e1 e2) 0) env1 ∧
      ctxVal env1 = .map E1 ∧ CtxR E1 P m emax emin [] (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitFA P m emax emin (s1 * s2) (quotP A B e1 e2) 0)) := by
  obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit (Dispatcher.ofTable Erlang.program.fun_table n)
    (anyE_ok P m emax emin) hP hle (s1 * s2, quotP A B e1 e2, 0, false) _ _ _ (stands_exact _ _ _ _) env henv
  obtain ⟨env2, h2, E1, G1, he1, hE1, hs1⟩ := div_int_reach (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
    (Dispatcher.ofTable Erlang.program.fun_table n) (ofTable_inner _ n) (anyE_ok P m emax emin).add
    s1 A e1 s2 B e2 hB0 fits _ env henv
    (fun env' => ∃ E1 G, ctxVal env' = .map E1 ∧ CtxR E1 P m emax emin [] (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitFA P m emax emin (s1 * s2) (quotP A B e1 e2) 0)))
    ⟨env', by rw [← hsign]; exact hr, E', G, he', hE', hs⟩
  exact ⟨env2, E1, G1, h2, he1, hE1, hs1⟩

theorem rem_runs (n : Nat) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (P : Nat) (m : Mode)
    (emax emin : Int) (hB0 : 0 < B) (hP : 1 ≤ P) (hle : emin ≤ emax) (fits : quotP A B e1 e2 < 10 ^ P)
    (env : Environment) (henv : ctxVal env = .map (anyE P m emax emin)) :
    ∃ env1 E1 G, Reach env («rem/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 A e1)
        (dec s2 B e2)) (fitVA P m emax emin s1 (remP A B e1 e2) (min e1 e2)) env1 ∧
      ctxVal env1 = .map E1 ∧ CtxR E1 P m emax emin [] (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitFA P m emax emin s1 (remP A B e1 e2) (min e1 e2))) := by
  obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit (Dispatcher.ofTable Erlang.program.fun_table n)
    (anyE_ok P m emax emin) hP hle (s1, remP A B e1 e2, min e1 e2, false) _ _ _ (stands_exact _ _ _ _) env henv
  obtain ⟨env2, h2, E1, G1, he1, hE1, hs1⟩ := rem_reach (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
    (Dispatcher.ofTable Erlang.program.fun_table n) (ofTable_inner _ n) (anyE_ok P m emax emin).add
    s1 A e1 s2 B e2 hB0 fits _ env henv
    (fun env' => ∃ E1 G, ctxVal env' = .map E1 ∧ CtxR E1 P m emax emin [] (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitFA P m emax emin s1 (remP A B e1 e2) (min e1 e2))))
    ⟨env', hr, E', G, he', hE', hs⟩
  exact ⟨env2, E1, G1, h2, he1, hE1, hs1⟩

theorem div_rem_runs (n : Nat) (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (P : Nat) (m : Mode)
    (emax emin : Int) (hsign : s1 * s2 = qSignP s1 s2) (hB0 : 0 < B) (hP : 1 ≤ P) (hmax : 0 ≤ emax)
    (hmin : emin ≤ 0) (fits : quotP A B e1 e2 < 10 ^ P) (env : Environment)
    (henv : ctxVal env = .map (anyE P m emax emin)) :
    ∃ env1 E1 G, Reach env («div_rem/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s1 A e1)
        (dec s2 B e2)) (.tuple #[fitVA P m emax emin (s1 * s2) (quotP A B e1 e2) 0,
          fitVA P m emax emin s1 (remP A B e1 e2) (min e1 e2)]) env1 ∧
      ctxVal env1 = .map E1 ∧ CtxR E1 P m emax emin [] (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (canon (fitFA P m emax emin (s1 * s2) (quotP A B e1 e2) 0 ++
        fitFA P m emax emin s1 (remP A B e1 e2) (min e1 e2)))) := by
  have hle : emin ≤ emax := by omega
  have h := anyE_ok P m emax emin
  obtain ⟨fv, ff⟩ := fitQ_spec P m emax emin (s1 * s2) _ hP hmax hmin fits
  rw [fv, ff, hsign]
  by_cases z : quotP A B e1 e2 = 0
  · obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit (Dispatcher.ofTable Erlang.program.fun_table n)
      h hP hle (s1, remP A B e1 e2, min e1 e2, false) _ _ _ (stands_exact _ _ _ _) env henv
    refine ⟨env', E', G, ?_, he', hE', ?_⟩
    · simp only [z, ite_true]
      exact div_rem_reach_zero _ _ (ofTable_inner _ n) h.add s1 A e1 s2 B e2 hB0 fits z _ _ env env env' henv
        (ctx4_zero_keep _ h hP hmax hmin _ env) hr
    · simp only [z, ne_eq, not_true_eq_false, false_and, ite_false, List.nil_append, canon_fitFA]
      exact hs
  · have hn := ndig_le_of_lt _ P hP fits
    have hp := ndig_pos (quotP A B e1 e2)
    have hx := exlim_nz_r h (qSignP s1 s2) (quotP A B e1 e2) 0 (ndig (quotP A B e1 e2)) (qSignP s1 s2)
      (quotP A B e1 e2) 0 false z
    have nsub : ¬ ((0 : Int) + ndig (quotP A B e1 e2) - 1 < emin ∨
        ((0 : Int) + ndig (quotP A B e1 e2) - 1 = emin ∧ (0 : Int) + ndig (quotP A B e1 e2) - 1 < emin)) := by
      omega
    by_cases ov : emax < (ndig (quotP A B e1 e2) : Int) - 1
    · rw [ite_t (by omega)] at hx
      obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit_ovf (Dispatcher.ofTable Erlang.program.fun_table n)
        h hP hle (s1, remP A B e1 e2, min e1 e2, false) _ _ _ (stands_exact _ _ _ _) env henv
      refine ⟨env', E', G, ?_, he', hE', ?_⟩
      · simp only [z, ov, ite_false, ite_true]
        exact div_rem_reach_pos _ _ (ofTable_inner _ n) h.add s1 A e1 s2 B e2 hB0 fits z _ _ _ env env' henv hx hr
      · simp only [z, ov, ne_eq, not_false_eq_true, and_self, ite_true]
        rw [hs, usort_canon _ (Or.inr rfl)]
    · rw [ite_f (by omega), ite_f nsub] at hx
      obtain ⟨env', E', G, hr, he', hE', hs⟩ := ctx4_fit (Dispatcher.ofTable Erlang.program.fun_table n)
        h hP hle (s1, remP A B e1 e2, min e1 e2, false) _ _ _ (stands_exact _ _ _ _) env henv
      refine ⟨env', E', G, ?_, he', hE', ?_⟩
      · simp only [z, ov, ite_false]
        exact div_rem_reach_pos _ _ (ofTable_inner _ n) h.add s1 A e1 s2 B e2 hB0 fits z _ [] _ env env' henv hx hr
      · simp only [z, ov, ne_eq, not_false_eq_true, true_and, ite_false, List.nil_append, canon_fitFA]
        exact hs

theorem div_int_in_any_context (x y ctx : Term)
    (requires : «div_int_in_any_context:requires/3» x y ctx = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_int_in_any_context:ensures/3» Erlang.program.fun_table depth x y ctx) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s1, A, e1, s2, B, e2, P, m, emax, emin, hs1, hs2, hB0, hP, hmin, hmax, fits, rfl, rfl, rfl⟩ :=
    div_any_req requires
  have hle : emin ≤ emax := by omega
  have hsign : s1 * s2 = qSignP s1 s2 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «div_int_in_any_context:ensures/3», pure_bind]
  obtain ⟨env', hin⟩ := in_any_context_reach (n + 2) P m emax emin hP hle
    (.function false "Elixir.Decimal.RangeLawsTest" "-div_int_in_any_context:ensures/3-fun-0-" 0
      #[.tuple #[.integer s1, .integer A, .integer e1],
        .tuple #[.integer s2, .integer B, .integer e2]])
    (fitVA P m emax emin (s1 * s2) (quotP A B e1 e2) 0) (fitFA P m emax emin (s1 * s2) (quotP A B e1 e2) 0)
    (fun env henv => by
    simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-div_int_in_any_context:ensures/3-fun-0-/0».call,
      «-div_int_in_any_context:ensures/3-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    exact div_int_runs n s1 A e1 s2 B e2 P m emax emin hsign hB0 hP hle fits env henv)
  refine seq_reach (env' := env') (Reach.bind hin ?_)
  simp only [div_int_expected_in_spec s1 A e1 s2 B e2 hB0, fit_in_spec _ _ _ _ _ _ _ hP, Result.ofExcept_ok,
    rok_bind, Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

theorem div_rem_in_any_context (x y ctx : Term)
    (requires : «div_rem_in_any_context:requires/3» x y ctx = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_rem_in_any_context:ensures/3» Erlang.program.fun_table depth x y ctx) =
        Lynx.Outcome.ok Lynx.Term.true := by
  have same : «div_rem_in_any_context:requires/3» x y ctx = «div_int_in_any_context:requires/3» x y ctx := by
    unfold «div_rem_in_any_context:requires/3» «div_int_in_any_context:requires/3»; rfl
  obtain ⟨s1, A, e1, s2, B, e2, P, m, emax, emin, hs1, hs2, hB0, hP, hmin, hmax, fits, rfl, rfl, rfl⟩ :=
    div_any_req (same ▸ requires)
  have hle : emin ≤ emax := by omega
  have hsign : s1 * s2 = qSignP s1 s2 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rfl
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  simp only [Lynx.apply_eq, «div_rem_in_any_context:ensures/3», pure_bind]
  obtain ⟨env1, hin1⟩ := in_any_context_reach (n + 2) P m emax emin hP hle
    (.function false "Elixir.Decimal.RangeLawsTest" "-div_rem_in_any_context:ensures/3-fun-0-" 0
      #[.tuple #[.integer s1, .integer A, .integer e1],
        .tuple #[.integer s2, .integer B, .integer e2]])
    (.tuple #[fitVA P m emax emin (s1 * s2) (quotP A B e1 e2) 0, fitVA P m emax emin s1 (remP A B e1 e2) (min e1 e2)])
    (canon (fitFA P m emax emin (s1 * s2) (quotP A B e1 e2) 0 ++
      fitFA P m emax emin s1 (remP A B e1 e2) (min e1 e2))) (fun env henv => by
    simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-div_rem_in_any_context:ensures/3-fun-0-/0».call,
      «-div_rem_in_any_context:ensures/3-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    exact div_rem_runs n s1 A e1 s2 B e2 P m emax emin hsign hB0 hP hmax hmin fits env henv)
  obtain ⟨env2, hin2⟩ := in_any_context_reach_from env1 (n + 2) P m emax emin hP hle
    (.function false "Elixir.Decimal.RangeLawsTest" "-div_int_and_rem_in/3-fun-0-" 0
      #[.tuple #[.integer s1, .integer A, .integer e1],
        .tuple #[.integer s2, .integer B, .integer e2]])
    (fitVA P m emax emin (s1 * s2) (quotP A B e1 e2) 0) (fitFA P m emax emin (s1 * s2) (quotP A B e1 e2) 0)
    (fun env henv => by
    simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-div_int_and_rem_in/3-fun-0-/0».call,
      «-div_int_and_rem_in/3-fun-0-/2», decimal_tuple, ofExcept_ok_bind]
    exact div_int_runs n s1 A e1 s2 B e2 P m emax emin hsign hB0 hP hle fits env henv)
  obtain ⟨env3, hin3⟩ := in_any_context_reach_from env2 (n + 2) P m emax emin hP hle
    (.function false "Elixir.Decimal.RangeLawsTest" "-div_int_and_rem_in/3-fun-1-" 0
      #[.tuple #[.integer s1, .integer A, .integer e1],
        .tuple #[.integer s2, .integer B, .integer e2]])
    (fitVA P m emax emin s1 (remP A B e1 e2) (min e1 e2)) (fitFA P m emax emin s1 (remP A B e1 e2) (min e1 e2))
    (fun env henv => by
    simp only [Erlang.program.«Elixir.Decimal.RangeLawsTest:-div_int_and_rem_in/3-fun-1-/0».call,
      «-div_int_and_rem_in/3-fun-1-/2», decimal_tuple, ofExcept_ok_bind]
    exact rem_runs n s1 A e1 s2 B e2 P m emax emin hB0 hP hle fits env henv)
  refine seq_reach (env' := env3) (Reach.bind hin1 ?_)
  simp only [«div_int_and_rem_in/3», pure_bind, bind_assoc]
  refine Reach.bind hin2 ?_
  dsimp only
  rw [show n + 2 + 1 = n + 3 by omega] at hin3
  simp only [bind_assoc]
  refine Reach.bind hin3 ?_
  dsimp only
  obtain ⟨-, ff⟩ := fitQ_spec P m emax emin (s1 * s2) _ hP hmax hmin fits
  have hL : fitFA P m emax emin (s1 * s2) (quotP A B e1 e2) 0 = [] ∨
      fitFA P m emax emin (s1 * s2) (quotP A B e1 e2) 0 = ["inexact", "overflow", "rounded"] := by
    rw [ff]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  simp only [append_atoms, Result.ofExcept_ok, rok_bind, usort_canon _ hL, pure_bind, Erlang.erlang.«==/2_self»]
  exact Reach.ok _ _

end DecimalLaws
