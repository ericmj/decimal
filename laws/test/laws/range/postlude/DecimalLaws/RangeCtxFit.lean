module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.RangeCtx

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/4` under a context with any precision `P`, rounding mode `m` and
exponent limits, without flags, returns `fitVA` of the exact decimal an operand
stands for and leaves the flags that sorted are `fitFA` of it (`ctx4_fit`). A
zero has its exponent held between etiny and emax, a value that fits is
returned as is, and any other value is rounded to `P` digits and then
overflows, goes through `subnormal/3`, or is kept, as `exponent_limits/5`
decides from the rounded adjusted exponent, which is the exact one or one more
(`rndCtx_fit`). So `exponent_limits/5` sends a result to `subnormal/3` exactly
when the exact adjusted exponent is below emin, and the digits the operand
stands for below its coefficient are among those rounding at etiny drops
(`qS_tail`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem mod_tailR (c k t d : Nat) (ht : t < 10 ^ k) :
    (c * 10 ^ k + t) % 10 ^ (d + k) = (c % 10 ^ d) * 10 ^ k + t := by
  have pk := pow10_posA k
  have q : (c * 10 ^ k + t) / 10 ^ k = c := by
    rw [Nat.mul_comm, Nat.mul_add_div pk, Nat.div_eq_of_lt ht, Nat.add_zero]
  rw [Nat.pow_add, Nat.mul_comm (10 ^ d), Nat.mod_mul, q]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rw [Nat.add_comm, Nat.mul_comm]

theorem mod_tail_ne (c k t d : Nat) (ht : t < 10 ^ k) :
    (c * 10 ^ k + t) % 10 ^ (d + k) ≠ 0 ↔ (c % 10 ^ d ≠ 0 ∨ t ≠ 0) := by
  rw [mod_tailR c k t d ht]
  have pk := pow10_posA k
  constructor
  · intro h
    by_cases t0 : t = 0
    · left; intro h0; apply h; rw [h0, t0]; simp
    · right; exact t0
  · rintro (h | h) h0
    · have : (c % 10 ^ d) * 10 ^ k = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h1 | h1 <;> omega
    · omega

/-- The value `context/4` rounds an operand to is the rounded exact decimal, and
its adjusted exponent is the exact one or one more. -/
theorem rndCtx_fit (P : Nat) (m : Mode) (s : Int) (c : Nat) (e : Int) (k t : Nat) (hP : 1 ≤ P) (c0 : c ≠ 0)
    (ht : t < 10 ^ k) (hbig : (k ≠ 0 ∨ t ≠ 0) → P < ndig c) :
    rndCtx P m s c e (decide (t ≠ 0)) = rndL P m s (c * 10 ^ k + t) (e - k) ∧
      (rndCtx P m s c e (decide (t ≠ 0))).1 = s ∧
      (rndCtx P m s c e (decide (t ≠ 0))).2.1 ≠ 0 ∧
      ndig (rndCtx P m s c e (decide (t ≠ 0))).2.1 = dgC P c ∧
      e + ndig c - 1 ≤ (rndCtx P m s c e (decide (t ≠ 0))).2.2 + (dgC P c : Int) - 1 ∧
      (rndCtx P m s c e (decide (t ≠ 0))).2.2 + (dgC P c : Int) - 1 ≤ e + ndig c := by
  by_cases big : P < ndig c
  · have r : rndCtx P m s c e (decide (t ≠ 0)) = rndC P m s c e (decide (t ≠ 0)) := by
      simp [rndCtx, big]
    have dg : dgC P c = P := by simp [dgC, big]
    rw [r, dg]
    obtain ⟨hs, hc0, hn, he⟩ := rndC_digits P m s c e (decide (t ≠ 0)) hP big
    refine ⟨rndC_tail P m s c e k t hP big ht, hs, hc0, hn, ?_, ?_⟩ <;>
      rcases he with he | ⟨-, -, he⟩ <;> rw [he] <;> omega
  · have k0 : k = 0 := Classical.byContradiction fun hk => big (hbig (Or.inl hk))
    have t0 : t = 0 := Classical.byContradiction fun hk => big (hbig (Or.inr hk))
    subst k0 t0
    have r : rndCtx P m s c e (decide ((0 : Nat) ≠ 0)) = (s, c, e) := by simp [rndCtx, big]
    have dg : dgC P c = ndig c := by simp [dgC, big]
    rw [r, dg]
    refine ⟨?_, rfl, c0, rfl, by simp, by simp; omega⟩
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Int.natCast_zero, Int.sub_zero]
    unfold rndL
    rw [ite_f big]

/-- The flags of a subnormal result: the signals of the rounding to the precision,
if any, are among those of the rounding at etiny. -/
theorem canon_sub (PS : List String) (q : Nat) (lost : Bool) (d : Nat)
    (hPS : PS = [] ∨ (0 < d ∧ (PS = ["rounded"] ∨ (PS = ["inexact", "rounded"] ∧ lost = true)))) :
    canon (PS ++ subSig q lost d) =
      if q = 0 then ["clamped", "inexact", "rounded", "subnormal", "underflow"]
      else if lost = true then ["inexact", "rounded", "subnormal", "underflow"]
      else if 0 < d then ["rounded", "subnormal"] else ["subnormal"] := by
  unfold subSig
  rcases hPS with rfl | ⟨hd, rfl | ⟨rfl, rfl⟩⟩
  · by_cases q0 : q = 0
    · simp only [q0, ite_true]; decide
    · by_cases l : lost = true
      · simp only [q0, l, ite_true, ite_false]; decide
      · by_cases d0 : 0 < d
        · simp only [q0, l, d0, ite_true, ite_false]; decide
        · simp only [q0, l, d0, ite_false]; decide
  · by_cases q0 : q = 0
    · simp only [q0, ite_true]; decide
    · by_cases l : lost = true
      · simp only [q0, l, ite_true, ite_false]; decide
      · simp only [q0, l, hd, ite_true, ite_false]; decide
  · by_cases q0 : q = 0
    · simp only [q0, ite_true]; decide
    · simp only [q0, ite_true, ite_false]; decide

theorem limSig_sub (q : Nat) (lost : Bool) (d : Nat) : LimSig (subSig q lost d) := by
  unfold subSig LimSig
  split
  · exact Or.inr (Or.inr (Or.inl rfl))
  · split
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · split
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem okSigs_sub (q : Nat) (lost : Bool) (d : Nat) : okSigs (subSig q lost d) := by
  unfold subSig
  split
  · simp [okSigs, okSig]
  · split
    · simp [okSigs, okSig]
    · split <;> simp [okSigs, okSig]

theorem ctx4_fit (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {emax emin : Int}
    {TL : List String} (h : CtxR E P m emax emin TL (atoms [])) (hP : 1 ≤ P) (hle : emin ≤ emax)
    (r : Int × Nat × Int × Bool) (s : Int) (X : Nat) (eX : Int) (hr : Stands P r s X eX)
    (env : Environment) (henv : ctxVal env = .map E) :
    ∃ env' E' G, Reach env («context/4» D (dec r.1 r.2.1 r.2.2.1) .nil (boolT r.2.2.2) (.map E))
        (fitVA P m emax emin s X eX) env' ∧
      ctxVal env' = .map E' ∧ CtxR E' P m emax emin TL (atoms G) ∧
      Erlang.lists.«sort/1» (atoms G) = .ok (atoms (fitFA P m emax emin s X eX)) := by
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
    have hm := merge_eq [] (clampSR P emax emin e) (Or.inl rfl)
    rw [atoms_nil] at hm
    have hok : okSigs (mergeL [] (clampSR P emax emin e)) := by
      unfold clampSR; split <;> simp [mergeL, recF, okSigs, okSig]
    obtain ⟨env', E', hr, he', hE'⟩ := handle_any D h hP hle _ hok (dec s' 0 (clampR P emax emin e)) env henv
    refine ⟨env', E', _, ?_, he', hE', ?_⟩
    · simp only [«context/4», cr_struct h, «context/5», boolT_false, Int.natCast_zero, dec_keys_coef,
        Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const,
        exlim_zero_r h, ofExcept_ok_bind, hm]
      have fv : fitVA P m emax emin s' 0 e = dec s' 0 (clampR P emax emin e) := by simp [fitVA, clampR]
      rw [fv]
      exact Reach.bind hr (Reach.ok _ _)
    · unfold clampSR fitFA
      by_cases hc : emax < e ∨ e < emin - P + 1
      · simp only [hc, ite_true]
        simp (config := {decide := true}) only [mergeL, recF, List.reverse_nil, List.not_mem_nil, ite_false]
        sort_eval
      · simp only [hc, ite_true, ite_false]
        simp [mergeL, recF, atoms]
        rw [Erlang.lists.«sort/1»]; rfl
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
    refine ⟨env, E, [], ?_, henv, h, ?_⟩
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
        rw [cond]
        exact Reach.ok _ _
    · rw [ff, atoms_nil]
      rw [Erlang.lists.«sort/1»]; rfl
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
      obtain ⟨env', E', hr, he', hE'⟩ := ctx4_round D h hP hle s' c e _ c0 hb' fits (ovV P m emax s')
        ["overflow", "inexact", "rounded"] (by simp [okSigs, okSig]) (by rw [hRd]; exact hx0) env henv
      have no : ¬ (e - (k : Int)) + (ndig (c * 10 ^ k + t) : Int) - 1 < emin := by rw [hadjX]; omega
      refine ⟨env', E', _, ?_, he', hE', ?_⟩
      · have fv : fitVA P m emax emin s' (c * 10 ^ k + t) (e - k) = ovV P m emax s' := by
          simp only [fitVA, X0, no, ovIff.mpr ov, ite_true, ite_false]
        rw [fv]; exact hr
      · rw [sort_out _ _ (psC_ok P c _) (Or.inr (Or.inl rfl))]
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
        obtain ⟨env', E', hr, he', hE'⟩ := ctx4_round D h hP hle s' c e _ c0 hb' fits _ _ (okSigs_sub _ _ _)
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
        · rw [sort_out _ _ (psC_ok P c _) (limSig_sub _ _ _)]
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
        obtain ⟨env', E', hr, he', hE'⟩ := ctx4_round D h hP hle s' c e _ c0 hb' fits _ [] (by simp [okSigs])
          (by rw [hRd]; exact hx0) env henv
        have no : ¬ (e - (k : Int)) + (ndig (c * 10 ^ k + t) : Int) - 1 < emin := by rw [hadjX]; omega
        refine ⟨env', E', _, ?_, he', hE', ?_⟩
        · have fv : fitVA P m emax emin s' (c * 10 ^ k + t) (e - k) = decA R := by
            simp only [fitVA, X0, no, (not_congr ovIff).mpr ov, ite_false, ← hR]
          rw [fv]; exact hr
        · rw [sort_out _ _ (psC_ok P c _) (Or.inl rfl)]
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

