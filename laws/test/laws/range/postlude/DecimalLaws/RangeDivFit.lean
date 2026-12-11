module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.RangeCtxFit
public import DecimalLaws.RangeSort

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/4` under a context with any precision, rounding mode and exponent
limits, without flags, on the exact remainder `div_rem/2` passes it. A zero
within the exponent limits is returned without touching the process dictionary
(`ctx4_zero_keep`). With the signals of an overflowing quotient,
`merge_signals/3` puts the remainder's own after them (`merge_ovf`), so
`context/4` returns `fitVA` of the remainder as without them, and the flags it
leaves, sorted, are those of the overflow and `fitFA` of the remainder
together (`ctx4_fit_ovf`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The signals the exponent limits give an overflowing quotient. -/
abbrev ovfL : List String := ["overflow", "inexact", "rounded"]

theorem ctx4_zero_keep (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int}
    {TL : List String} (h : CtxR E P m emax emin TL (atoms [])) (hP : 1 ≤ P) (hmax : 0 ≤ emax) (hmin : emin ≤ 0)
    (s : Int) (env : Environment) :
    Reach env («context/4» D (dec s 0 0) .nil (.atom "false") (.map E)) (dec s 0 0) env := by
  have hm := merge_eq [] (clampSR P emax emin 0) (Or.inl rfl)
  have c0 : clampSR P emax emin 0 = [] := by unfold clampSR; rw [ite_f (by omega)]
  have r0 : clampR P emax emin 0 = 0 := by unfold clampR; rw [ite_f (by omega), ite_f (by omega)]
  rw [c0] at hm
  simp only [mergeL, List.reverse_nil, atoms_nil] at hm
  simp only [«context/4», cr_struct h, «context/5», dec_keys_coef, Term.atom.injEq, String.reduceEq, imp_self,
    reduceCtorEq, false_and, and_false, forall_const, exlim_zero_r h, ofExcept_ok_bind, hm, r0, c0, atoms_nil]
  exact Reach.bind (Reach.ok _ _) (Reach.ok _ _)

theorem append_atoms (L1 L2 : List String) :
    Erlang.erlang.«++/2» (atoms L1) (atoms L2) = .ok (atoms (L1 ++ L2)) := by
  induction L1 with
  | nil => rfl
  | cons a L ih =>
    rw [atoms_cons, List.cons_append, atoms_cons]
    simp only [Erlang.erlang.«++/2», ih]
    rfl

theorem merge_ovf (PS ES : List String) (hPS : PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"]) :
    «merge_signals/3» (atoms ovfL) (atoms PS) (atoms ES) = .ok (atoms (recF ES (recF PS ovfL))) := by
  cases ES with
  | nil =>
    rcases hPS with rfl | rfl | rfl <;> rfl
  | cons a ES =>
    rw [atoms_cons, «merge_signals/3»]
    · rcases hPS with rfl | rfl | rfl <;>
        simp only [reduceCtorEq, imp_self, forall_const, Lynx.Except.ok_bind, put_uniq_atoms, ← atoms_cons] <;>
        rfl
    all_goals (intro _ h; cases h)

/-- The flags `fitFA` lists are sorted, each once. -/
theorem usort_fitFA (P : Nat) (m : Mode) (emax emin s : Int) (X : Nat) (e : Int) :
    Erlang.lists.«usort/1» (atoms (fitFA P m emax emin s X e)) = .ok (atoms (fitFA P m emax emin s X e)) := by
  unfold fitFA
  repeat' split
  all_goals rfl

theorem sort_ovf (PS ES : List String) (hPS : PS = [] ∨ PS = ["rounded"] ∨ PS = ["inexact", "rounded"])
    (hES : LimSig ES) :
    Erlang.lists.«sort/1» (atoms (recF (recF ES (recF PS ovfL)) [])) =
      Erlang.lists.«usort/1» (atoms (["inexact", "overflow", "rounded"] ++ canon (PS ++ ES))) := by
  rcases hPS with rfl | rfl | rfl <;> rcases hES with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `context/4` with the signals of an overflowing quotient on a nonzero value
that doesn't fit, or comes with a sticky bit, rounds it as without them and
records the rounding's and the exponent limits' signals after them. -/
theorem ctx4_round_ovf (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int}
    {TL : List String} (h : CtxR E P m emax emin TL (atoms [])) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (s : Int) (c : Nat) (e : Int) (b : Bool) (c0 : c ≠ 0) (hb : b = true → P < ndig c)
    (nfit : ¬ (b = false ∧ ndig c ≤ P ∧ ¬ emax < e + ndig c - 1 ∧ ¬ e + ndig c - 1 < emin))
    (V : Term) (ES : List String) (hES : okSigs ES)
    (hx : «exponent_limits/5» (decA (rndCtx P m s c e b)) (.integer (dgC P c)) (.map E) (dec s c e)
      (boolT b) = .ok (.tuple #[V, atoms ES]))
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env' E', Reach env («context/4» D (dec s c e) (atoms ovfL) (boolT b) (.map E)) V env' ∧
      ctxVal env' = .map E' ∧ CtxR E' P m emax emin TL (atoms (recF (recF ES (recF (psC P c b) ovfL)) [])) := by
  have hm := merge_ovf (psC P c b) ES (psC_ok P c b)
  have hok : okSigs (recF ES (recF (psC P c b) ovfL)) := by
    have hp : okSigs (psC P c b) := by
      rcases psC_ok P c b with h1 | h1 | h1 <;> rw [h1] <;> simp [okSigs, okSig]
    exact recF_ok _ _ hES (recF_ok _ _ hp (by simp [okSigs, okSig]))
  obtain ⟨env', E', hr, he', hE'⟩ := handle_any D h hP hle _ hok V env henv
  refine ⟨env', E', ?_, he', hE'⟩
  by_cases big : P < ndig c
  · have r : rndCtx P m s c e b = rndC P m s c e b := by simp [rndCtx, big]
    have dg : dgC P c = P := by simp [dgC, big]
    have ps : psC P c b = lostSig (b || decide (c % 10 ^ (ndig c - P) ≠ 0)) := by simp [psC, big]
    rw [r, dg] at hx
    rw [ps] at hm hr
    cases b
    · have c0' : (c : Int) ≠ 0 := by omega
      have hp := precision_fl s c e (.integer (ndig c)) (Or.inr ⟨rfl, rfl⟩) P m false big
      simp only [«context/4», cr_struct h, «context/5», boolT_false, dec_keys_coef,
        Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
      split
      · rename_i heq; simp at heq; omega
      · simp only [dec_keys3, cr_struct h, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
          coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
          cr_prec h, cr_emax h, cr_emin h, cr_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
          not_bool, rand_bool]
        have cond : (decide ((ndig c : Int) ≤ (P : Int)) && !decide (emax < e + ndig c - 1) &&
            !decide (e + ndig c - 1 < emin)) = false := by simp; omega
        rw [cond]
        simp only [boolT_false] at hp hx
        simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
        exact Reach.bind hr (Reach.ok _ _)
    · have hp := precision_fl s c e (.atom "nil") (Or.inl ⟨rfl, rfl⟩) P m true big
      simp only [boolT_true] at hp hx
      simp only [«context/4», cr_struct h, «context/5», boolT_true, cr_prec h, cr_round h,
        Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx, hm]
      exact Reach.bind hr (Reach.ok _ _)
  · have bf : b = false := by cases b; rfl; exact absurd (hb rfl) big
    subst bf
    have r : rndCtx P m s c e false = (s, c, e) := by simp [rndCtx, big]
    have dg : dgC P c = ndig c := by simp [dgC, big]
    have ps : psC P c false = [] := by simp [psC, big]
    rw [r, dg] at hx
    rw [ps] at hm hr
    have hp := precision_small s c e P m (by omega)
    have c0' : (c : Int) ≠ 0 := by omega
    simp only [«context/4», cr_struct h, «context/5», boolT_false, dec_keys_coef,
      Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
    split
    · rename_i heq; simp at heq; omega
    · simp only [dec_keys3, cr_struct h, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
        coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
        cr_prec h, cr_emax h, cr_emin h, cr_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
        not_bool, rand_bool]
      have cond : (decide ((ndig c : Int) ≤ (P : Int)) && !decide (emax < e + ndig c - 1) &&
          !decide (e + ndig c - 1 < emin)) = false := by
        have nf : ¬ (¬ emax < e + ndig c - 1 ∧ ¬ e + ndig c - 1 < emin) := fun hh => nfit ⟨rfl, by omega, hh⟩
        simp; omega
      rw [cond]
      simp only [decA, boolT_false] at hx hp
      simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
      exact Reach.bind hr (Reach.ok _ _)

/-- `ctx4_fit` with the signals of an overflowing quotient: the same result, and
those signals among the flags. -/
theorem ctx4_fit_ovf (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int}
    {TL : List String} (h : CtxR E P m emax emin TL (atoms [])) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (r : Int × Nat × Int × Bool) (s : Int) (X : Nat) (eX : Int) (hr : Stands P r s X eX)
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env' E' G, Reach env («context/4» D (dec r.1 r.2.1 r.2.2.1) (atoms ovfL) (boolT r.2.2.2) (.map E))
        (fitVA P m emax emin s X eX) env' ∧
      ctxVal env' = .map E' ∧ CtxR E' P m emax emin TL (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) =
        Erlang.lists.«usort/1» (atoms (["inexact", "overflow", "rounded"] ++ fitFA P m emax emin s X eX)) := by
  rcases r with ⟨s', c, e, b⟩
  obtain ⟨hs', k, t, ht, hX, he, hb, hbig⟩ := hr
  simp only at hs' hX he hb hbig ⊢
  subst hs' hX he hb
  by_cases c0 : c = 0
  · -- A zero is held between etiny and emax.
    subst c0
    have k0 : k = 0 := Classical.byContradiction fun hk => by
      have := hbig (Or.inl hk); rw [ndig_zero] at this; omega
    have t0 : t = 0 := Classical.byContradiction fun hk => by
      have := hbig (Or.inr hk); rw [ndig_zero] at this; omega
    subst k0 t0
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Int.natCast_zero, Int.sub_zero, Nat.zero_mul,
      ne_eq, not_true_eq_false, decide_false]
    have hm := merge_ovf [] (clampSR P emax emin e) (Or.inl rfl)
    rw [atoms_nil] at hm
    have hok : okSigs (recF (clampSR P emax emin e) (recF [] ovfL)) := by
      unfold clampSR; split <;> simp [recF, okSigs, okSig]
    obtain ⟨env', E', hr, he', hE'⟩ := handle_any D h hP hle _ hok (dec s' 0 (clampR P emax emin e)) env henv
    refine ⟨env', E', _, ?_, he', hE', ?_⟩
    · simp only [«context/4», cr_struct h, «context/5», boolT_false, Int.natCast_zero, dec_keys_coef,
        Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const,
        exlim_zero_r h, ofExcept_ok_bind, hm]
      have fv : fitVA P m emax emin s' 0 e = dec s' 0 (clampR P emax emin e) := by simp [fitVA, clampR]
      rw [fv]
      exact Reach.bind hr (Reach.ok _ _)
    · unfold clampSR fitFA
      by_cases hc : emax < e ∨ e < emin - P + 1 <;> simp only [hc, ite_true, ite_false] <;> rfl
  have c1 : 1 ≤ c := by omega
  have nX := ndig_tailA c k t c1 ht
  have X0 : c * 10 ^ k + t ≠ 0 := by
    have := Nat.mul_pos (by omega : 0 < c) (pow10_posA k); omega
  have hadjX : (e - (k : Int)) + (ndig (c * 10 ^ k + t) : Int) - 1 = e + ndig c - 1 := by
    rw [nX]; push_cast; omega
  by_cases fits : decide (t ≠ 0) = false ∧ ndig c ≤ P ∧ ¬ emax < e + ndig c - 1 ∧ ¬ e + ndig c - 1 < emin
  · -- A value that fits is returned as is.
    obtain ⟨hb0, hn, hi, hlo⟩ := fits
    have k0 : k = 0 := Classical.byContradiction fun hk => by have := hbig (Or.inl hk); omega
    have t0 : t = 0 := by simpa using hb0
    subst k0 t0
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Int.natCast_zero, Int.sub_zero, ne_eq,
      not_true_eq_false, decide_false]
    have c0' : (c : Int) ≠ 0 := by omega
    have r : rndL P m s' c e = (s', c, e) := by unfold rndL; rw [ite_f (by omega)]
    have no : ¬ emax < adjL P m s' c e := by unfold adjL; rw [r]; simp only; omega
    have fv : fitVA P m emax emin s' c e = dec s' c e := by
      simp only [fitVA, c0, ite_false, hlo, no, r, decA]
    have ff : fitFA P m emax emin s' c e = [] := by
      have hm : c % 10 ^ (ndig c - P) = 0 := by rw [show ndig c - P = 0 by omega]; simp [Nat.mod_one]
      simp only [fitFA, c0, hlo, no, hm, ite_false, show ¬ P < ndig c by omega, ne_eq, not_true_eq_false]
    obtain ⟨env', E', hr, he', hE'⟩ := handle_any D h hP hle ovfL (by simp [okSigs, okSig]) (dec s' c e) env henv
    refine ⟨env', E', _, ?_, he', hE', ?_⟩
    · rw [fv]
      simp only [«context/4», cr_struct h, «context/5», boolT_false, dec_keys_coef,
        Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
      split
      · rename_i heq; simp at heq; omega
      · simp only [dec_keys3, cr_struct h, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
          coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
          cr_prec h, cr_emax h, cr_emin h, cr_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
          not_bool, rand_bool]
        have cond : (decide ((ndig c : Int) ≤ (P : Int)) && !decide (emax < e + ndig c - 1) &&
            !decide (e + ndig c - 1 < emin)) = true := by simp; omega
        rw [cond, boolT_true]
        exact Reach.bind hr (Reach.ok _ _)
    · rw [ff]; rfl
  · -- Any other value is rounded and the exponent limits applied.
    obtain ⟨hR, hRs, hRc, hRn, hA1, hA2⟩ := rndCtx_fit P m s' c e k t hP c0 ht hbig
    have hb' : decide (t ≠ 0) = true → P < ndig c := fun hb => hbig (Or.inr (by simpa using hb))
    have hx0 := exlim_nz_r h s' (rndCtx P m s' c e (decide (t ≠ 0))).2.1
      (rndCtx P m s' c e (decide (t ≠ 0))).2.2 (dgC P c) s' c e (decide (t ≠ 0)) hRc
    have decR : decA (rndCtx P m s' c e (decide (t ≠ 0))) =
        dec s' (rndCtx P m s' c e (decide (t ≠ 0))).2.1 (rndCtx P m s' c e (decide (t ≠ 0))).2.2 := by
      simp only [decA, hRs]
    rw [← decR] at hx0
    generalize hRd : rndCtx P m s' c e (decide (t ≠ 0)) = R at hR hRs hRc hRn hA1 hA2 hx0 decR
    have ovIff : emax < adjL P m s' (c * 10 ^ k + t) (e - k) ↔ emax < R.2.2 + (dgC P c : Int) - 1 := by
      unfold adjL; rw [← hR, hRn]
    by_cases ov : emax < R.2.2 + (dgC P c : Int) - 1
    · -- Overflow.
      rw [ite_t ov] at hx0
      obtain ⟨env', E', hr, he', hE'⟩ := ctx4_round_ovf D h hP hle s' c e _ c0 hb' fits (ovV P m emax s')
        ["overflow", "inexact", "rounded"] (by simp [okSigs, okSig]) (by rw [hRd]; exact hx0) env henv
      have no : ¬ (e - (k : Int)) + (ndig (c * 10 ^ k + t) : Int) - 1 < emin := by rw [hadjX]; omega
      refine ⟨env', E', _, ?_, he', hE', ?_⟩
      · have fv : fitVA P m emax emin s' (c * 10 ^ k + t) (e - k) = ovV P m emax s' := by
          simp only [fitVA, X0, no, ovIff.mpr ov, ite_true, ite_false]
        rw [fv]; exact hr
      · rw [sort_ovf _ _ (psC_ok P c _) (Or.inr (Or.inl rfl))]
        have ff : fitFA P m emax emin s' (c * 10 ^ k + t) (e - k) = ["inexact", "overflow", "rounded"] := by
          simp only [fitFA, X0, no, ovIff.mpr ov, ite_true, ite_false]
        rw [ff]
        rcases psC_ok P c (decide (t ≠ 0)) with h1 | h1 | h1 <;> rw [h1] <;> rfl
    · rw [ite_f ov] at hx0
      by_cases sub : R.2.2 + (dgC P c : Int) - 1 < emin ∨
          (R.2.2 + (dgC P c : Int) - 1 = emin ∧ e + ndig c - 1 < emin)
      · -- Subnormal rounding at etiny.
        have hadj : e + (ndig c : Int) - 1 < emin := by omega
        have hbd : decide (t ≠ 0) = true → 1 ≤ tdA P emin e := fun hb => by
          have := hb' hb; unfold tdA; omega
        rw [ite_t sub, subnormal_r h s' c e _ c0 hbd] at hx0
        obtain ⟨env', E', hr, he', hE'⟩ := ctx4_round_ovf D h hP hle s' c e _ c0 hb' fits _ _ (okSigs_sub _ _ _)
          (by rw [hRd]; exact hx0) env henv
        have yes : (e - (k : Int)) + (ndig (c * 10 ^ k + t) : Int) - 1 < emin := by rw [hadjX]; exact hadj
        -- The rounding at etiny of the exact decimal.
        have tail : qL m s' (c * 10 ^ k + t) (tdA P emin (e - k)) = qS m s' c (tdA P emin e) (decide (t ≠ 0)) ∧
            e - (k : Int) + (tdA P emin (e - k) : Int) = e + tdA P emin e ∧
            ((c * 10 ^ k + t) % 10 ^ tdA P emin (e - k) ≠ 0 ↔
              (decide (t ≠ 0) || decide (c % 10 ^ tdA P emin e ≠ 0)) = true) ∧
            (0 < tdA P emin (e - k) ↔ 0 < tdA P emin e) := by
          by_cases kt : k = 0 ∧ t = 0
          · obtain ⟨rfl, rfl⟩ := kt
            simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Int.natCast_zero, Int.sub_zero, ne_eq,
              not_true_eq_false, decide_false, Bool.false_or, decide_eq_true_eq, and_self, and_true, iff_self]
            by_cases d0 : tdA P emin e = 0
            · rw [d0, qL_zero, qS_zero]
            · have := qS_tail m s' c (tdA P emin e) 0 0 (by omega) (by simp)
              simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, ne_eq, not_true_eq_false,
                decide_false] at this
              exact this.symm
          · have big : P < ndig c := hbig (by omega)
            have dk : tdA P emin (e - k) = tdA P emin e + k := by unfold tdA; omega
            have d1 : 1 ≤ tdA P emin e := by unfold tdA; omega
            rw [dk, ← qS_tail m s' c _ k t d1 ht, mod_tail_ne c k t _ ht]
            refine ⟨rfl, by push_cast; omega, ?_, by omega⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            exact Or.comm
        obtain ⟨t1, t2, t3, t4⟩ := tail
        refine ⟨env', E', _, ?_, he', hE', ?_⟩
        · have fv : fitVA P m emax emin s' (c * 10 ^ k + t) (e - k) =
              dec s' (qS m s' c (tdA P emin e) (decide (t ≠ 0))) (e + tdA P emin e) := by
            simp only [fitVA, X0, yes, ite_true, ite_false, t1, t2]
          rw [fv]; exact hr
        · rw [sort_ovf _ _ (psC_ok P c _) (limSig_sub _ _ _)]
          have hPS : psC P c (decide (t ≠ 0)) = [] ∨ (0 < tdA P emin e ∧ (psC P c (decide (t ≠ 0)) = ["rounded"] ∨
              (psC P c (decide (t ≠ 0)) = ["inexact", "rounded"] ∧
                (decide (t ≠ 0) || decide (c % 10 ^ tdA P emin e ≠ 0)) = true))) := by
            unfold psC lostSig
            by_cases big : P < ndig c
            · right
              have dpos : ndig c - P ≤ tdA P emin e := by unfold tdA; omega
              refine ⟨by unfold tdA; omega, ?_⟩
              simp only [big, ite_true]
              split
              · rename_i hl
                right
                refine ⟨rfl, ?_⟩
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hl ⊢
                rcases hl with hl | hl
                · exact Or.inl hl
                · right
                  intro h0
                  apply hl
                  have : c % 10 ^ tdA P emin e % 10 ^ (ndig c - P) = c % 10 ^ (ndig c - P) :=
                    Nat.mod_mod_of_dvd c (Nat.pow_dvd_pow 10 dpos)
                  rw [← this, h0]; simp
              · exact Or.inl rfl
            · left; simp [big]
          rw [canon_sub _ _ _ _ hPS]
          have ff : fitFA P m emax emin s' (c * 10 ^ k + t) (e - k) =
              if qS m s' c (tdA P emin e) (decide (t ≠ 0)) = 0 then
                ["clamped", "inexact", "rounded", "subnormal", "underflow"]
              else if (decide (t ≠ 0) || decide (c % 10 ^ tdA P emin e ≠ 0)) = true then
                ["inexact", "rounded", "subnormal", "underflow"]
              else if 0 < tdA P emin e then ["rounded", "subnormal"] else ["subnormal"] := by
            simp only [fitFA, X0, yes, ite_true, ite_false, t1]
            by_cases q0 : qS m s' c (tdA P emin e) (decide (t ≠ 0)) = 0
            · simp only [q0, ite_true]
            · simp only [q0, ite_false]
              by_cases l : (decide (t ≠ 0) || decide (c % 10 ^ tdA P emin e ≠ 0)) = true
              · simp only [t3.mpr l, l, ite_true, ne_eq, not_false_eq_true]
              · have l' : ¬ (c * 10 ^ k + t) % 10 ^ tdA P emin (e - k) ≠ 0 := fun hh => l (t3.mp hh)
                simp only [l, l', t4, ite_false, Bool.false_eq_true]
          rw [ff]
      · -- A result in range is kept.
        rw [ite_f sub] at hx0
        obtain ⟨env', E', hr, he', hE'⟩ := ctx4_round_ovf D h hP hle s' c e _ c0 hb' fits _ [] (by simp [okSigs])
          (by rw [hRd]; exact hx0) env henv
        have no : ¬ (e - (k : Int)) + (ndig (c * 10 ^ k + t) : Int) - 1 < emin := by rw [hadjX]; omega
        refine ⟨env', E', _, ?_, he', hE', ?_⟩
        · have fv : fitVA P m emax emin s' (c * 10 ^ k + t) (e - k) = decA R := by
            simp only [fitVA, X0, no, (not_congr ovIff).mpr ov, ite_false, ← hR]
          rw [fv]; exact hr
        · rw [sort_ovf _ _ (psC_ok P c _) (Or.inl rfl)]
          have ff : fitFA P m emax emin s' (c * 10 ^ k + t) (e - k) = canon (psC P c (decide (t ≠ 0)) ++ []) := by
            simp only [fitFA, X0, no, (not_congr ovIff).mpr ov, ite_false]
            unfold psC lostSig
            by_cases big : P < ndig c
            · have nk : ndig (c * 10 ^ k + t) - P = (ndig c - P) + k := by omega
              by_cases l : c % 10 ^ (ndig c - P) ≠ 0 ∨ t ≠ 0
              · have l' : (decide (t ≠ 0) || decide (c % 10 ^ (ndig c - P) ≠ 0)) = true := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.comm.mp l
                have lX : (c * 10 ^ k + t) % 10 ^ (ndig (c * 10 ^ k + t) - P) ≠ 0 := by
                  rw [nk]; exact (mod_tail_ne c k t _ ht).mpr l
                rw [ite_t lX]
                simp only [big, l', ite_true]; rfl
              · have l' : (decide (t ≠ 0) || decide (c % 10 ^ (ndig c - P) ≠ 0)) = false := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                  exact ⟨fun h => l (Or.inr h), fun h => l (Or.inl h)⟩
                have lX : ¬ (c * 10 ^ k + t) % 10 ^ (ndig (c * 10 ^ k + t) - P) ≠ 0 := by
                  rw [nk]; exact fun hh => l ((mod_tail_ne c k t _ ht).mp hh)
                rw [ite_f lX, ite_t (show P < ndig (c * 10 ^ k + t) by omega)]
                simp only [big, l', ite_true, ite_false, Bool.false_eq_true]; rfl
            · have k0 : k = 0 := Classical.byContradiction fun hk => big (hbig (Or.inl hk))
              have t0 : t = 0 := Classical.byContradiction fun hk => big (hbig (Or.inr hk))
              subst k0 t0
              have hm : c % 10 ^ (ndig c - P) = 0 := by rw [show ndig c - P = 0 by omega]; simp [Nat.mod_one]
              simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, hm, big, ite_false, ne_eq, not_true_eq_false]
              rfl
          rw [ff]

end DecimalLaws
