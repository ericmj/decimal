module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.AnyCode
public import DecimalLaws.Ctx5

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/4` under a context with any precision `P` and rounding mode returns a
nonzero value of at most `P` digits as is, and rounds a longer one, with or
without a sticky bit, as `precision/5` does (`ctx4_any`), whenever the result's
adjusted exponent is from emin to emax. A carry that lifts a value just below
emin to it goes through `subnormal/3`, which rounds the value again to the
same decimal.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- What `context/4` returns for a nonzero coefficient `c` and sticky bit `b`. -/
def rndCtx (P : Nat) (m : Mode) (s : Int) (c : Nat) (e : Int) (b : Bool) : Int × Nat × Int :=
  if P < ndig c then rndC P m s c e b else (s, c, e)

/-- A carry to `10 ^ P` leaves `10 ^ (P - 1) - 1` above the next digit, a 9,
so rounding one more digit off rounds up to `10 ^ (P - 1)`. -/
theorem qS_carry (m : Mode) (s : Int) (c d P : Nat) (b : Bool) (hP : 1 ≤ P)
    (hc : c < 10 ^ (d + P)) (h : qC m s c d b = 10 ^ P) : qS m s c (d + 1) b = 10 ^ (P - 1) := by
  have pd := pow10_posA d
  have lt : c / 10 ^ d < 10 ^ P := by
    rw [Nat.div_lt_iff_lt_mul pd, ← Nat.pow_add, Nat.add_comm]; exact hc
  have e10 := pow_pred_mul P hP
  have pp := pow10_posA (P - 1)
  unfold qC at h
  generalize hi : incC m s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1)) (b || decide (c % 10 ^ (d - 1) ≠ 0)) = inc
    at h
  have q : c / 10 ^ d = 10 ^ P - 1 := by cases inc <;> simp at h <;> omega
  have it : inc = true := by cases inc <;> simp at h ⊢ <;> omega
  subst it
  have q1 : c / 10 ^ (d + 1) = 10 ^ (P - 1) - 1 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, q]; omega
  have g9 : c % 10 ^ (d + 1) / 10 ^ (d + 1 - 1) = 9 := by
    rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mod_mul_right_div_self, q]; omega
  unfold qS
  rw [q1, g9]
  have inc' : ∀ r : Bool, incC m s (10 ^ (P - 1) - 1) 9 r = true := by
    intro r
    cases m <;> simp only [incC] at hi ⊢ <;> simp_all
  rw [inc']
  simp; omega

/-- The rounded result of `exponent_limits/5`, including a carry to emin. -/
theorem exponent_limits_rnd_any {E : List (Term × Term)} {P : Nat} {m : Mode} {F : Term} (h : CtxOk E P m F)
    (hP : 1 ≤ P) (s : Int) (c : Nat) (e : Int) (b : Bool) (hc : P < ndig c)
    (n1 : -6143 ≤ (rndC P m s c e b).2.2 + P - 1) (n2 : (rndC P m s c e b).2.2 + P - 1 ≤ 6144) :
    ∃ ES : List String, okSigs ES ∧
      «exponent_limits/5» (decA (rndC P m s c e b)) (.integer P) (.map E) (dec s c e) (boolT b) =
        .ok (.tuple #[decA (rndC P m s c e b), atoms ES]) := by
  obtain ⟨hs, hc0, hn, he⟩ := rndC_digits P m s c e b hP hc
  by_cases nt : (rndC P m s c e b).2.2 + P - 1 = -6143 ∧ e + ndig c - 1 < -6143
  · rcases he with he | ⟨top, hq, he⟩
    · omega
    · obtain ⟨d, hd⟩ : ∃ d, ndig c - P = d := ⟨_, rfl⟩
      rw [hd] at top he
      have hk : -6143 - (P : Int) + 1 - e = ((d + 1 : Nat) : Int) := by push_cast; omega
      obtain ⟨L, hL, hsub⟩ := subnormal_any h s c e b (d + 1) hk (by omega) (by omega)
      have lt : c < 10 ^ (d + P) := by rw [← hd, Nat.sub_add_cancel (by omega)]; exact ndig_lt c
      rw [qS_carry m s c d P b hP lt top] at hsub
      refine ⟨L, hL, ?_⟩
      have r : decA (rndC P m s c e b) = dec s (10 ^ (P - 1) : Nat) (e + ((d + 1 : Nat) : Int)) := by
        simp only [decA, hs, hq, he]; push_cast; rw [Int.add_assoc]
      rw [r]
      exact exponent_limits_tiny_any h s _ _ s c e b (by simp) (by push_cast; omega) nt.2 _ hsub
  · refine ⟨[], by simp [okSigs], ?_⟩
    have := exponent_limits_keep_any h (rndC P m s c e b).1 (rndC P m s c e b).2.1 (rndC P m s c e b).2.2 s c e b
      hc0 n1 n2 nt
    rw [hs] at this
    simp only [decA, hs]
    exact this

theorem ctx4_true_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {G : List String}
    (h : CtxOk E P m (atoms G)) (hP : 1 ≤ P) (s : Int) (c : Nat) (e : Int) (hc : P < ndig c)
    (n1 : -6143 ≤ (rndC P m s c e true).2.2 + P - 1) (n2 : (rndC P m s c e true).2.2 + P - 1 ≤ 6144)
    (env : Environment) :
    ∃ env', Reach env («context/4» D (dec s c e) .nil (boolT true) (.map E)) (decA (rndC P m s c e true)) env' := by
  obtain ⟨ES, hES, hx⟩ := exponent_limits_rnd_any h hP s c e true hc n1 n2
  obtain ⟨PS, hPS, hp⟩ := precision_any s c e (.atom "nil") (Or.inl ⟨rfl, rfl⟩) P m true hc
  obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES (Or.inr hPS) hES
  obtain ⟨env', hr⟩ := handle_error_reach D h hP S hS (decA (rndC P m s c e true)) env
  refine ⟨env', ?_⟩
  simp only [boolT_true] at hp hx
  simp only [«context/4», ck_struct h, «context/5», boolT_true, ck_prec h, ck_round h,
    Result.pure_eq_ok, rok_bind, hp, ofExcept_ok_bind, hx, hm]
  exact Reach.bind hr (Reach.ok _ _)

theorem ctx4_false_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {G : List String}
    (h : CtxOk E P m (atoms G)) (hP : 1 ≤ P) (s : Int) (c : Nat) (e : Int) (c0 : c ≠ 0)
    (n1 : -6143 ≤ (rndCtx P m s c e false).2.2 + ndig (rndCtx P m s c e false).2.1 - 1)
    (n2 : (rndCtx P m s c e false).2.2 + ndig (rndCtx P m s c e false).2.1 - 1 ≤ 6144)
    (env : Environment) :
    ∃ env', Reach env («context/4» D (dec s c e) .nil (boolT false) (.map E)) (decA (rndCtx P m s c e false))
      env' := by
  have c0' : (c : Int) ≠ 0 := by omega
  simp only [«context/4», ck_struct h, «context/5», boolT_false, dec_keys_coef,
    Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, false_and, and_false, forall_const]
  split
  · rename_i heq; simp at heq; omega
  · simp only [dec_keys3, ck_struct h, rguard_true, rguard_false, isMember_nil_bool, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, Result.guard_eq, Result.tryWith_ok,
      coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
      ck_prec h, ck_emax h, ck_emin h, ck_round h, Result.pure_eq_ok, cmp_le, above_emax_int, below_emin_int,
      not_bool, rand_bool]
    by_cases big : P < ndig c
    · have r : rndCtx P m s c e false = rndC P m s c e false := by simp [rndCtx, big]
      rw [r] at n1 n2 ⊢
      obtain ⟨-, -, hn, -⟩ := rndC_digits P m s c e false hP big
      rw [hn] at n1 n2
      obtain ⟨ES, hES, hx⟩ := exponent_limits_rnd_any h hP s c e false big n1 n2
      obtain ⟨PS, hPS, hp⟩ := precision_any s c e (.integer (ndig c)) (Or.inr ⟨rfl, rfl⟩) P m false big
      obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES (Or.inr hPS) hES
      obtain ⟨env', hr⟩ := handle_error_reach D h hP S hS (decA (rndC P m s c e false)) env
      have cond : (decide ((ndig c : Int) ≤ P) && !decide (6144 < e + ndig c - 1) &&
          !decide (e + ndig c - 1 < -6143)) = false := by simp; omega
      rw [cond]
      simp only [boolT_false] at hp hx
      simp only [boolT_false, hp, ofExcept_ok_bind, hx, hm]
      exact ⟨env', Reach.bind hr (Reach.ok _ _)⟩
    · have r : rndCtx P m s c e false = (s, c, e) := by simp [rndCtx, big]
      rw [r] at n1 n2 ⊢
      have cond : (decide ((ndig c : Int) ≤ P) && !decide (6144 < e + ndig c - 1) &&
          !decide (e + ndig c - 1 < -6143)) = true := by simp at n1 n2 ⊢; omega
      rw [cond]
      exact ⟨env, Reach.ok _ _⟩

theorem ctx4_any (D : Dispatcher) {E : List (Term × Term)} {P : Nat} {m : Mode} {G : List String}
    (h : CtxOk E P m (atoms G)) (hP : 1 ≤ P) (s : Int) (c : Nat) (e : Int) (b : Bool) (c0 : c ≠ 0)
    (hb : b = true → P < ndig c)
    (n1 : -6143 ≤ (rndCtx P m s c e b).2.2 + ndig (rndCtx P m s c e b).2.1 - 1)
    (n2 : (rndCtx P m s c e b).2.2 + ndig (rndCtx P m s c e b).2.1 - 1 ≤ 6144)
    (env : Environment) :
    ∃ env', Reach env («context/4» D (dec s c e) .nil (boolT b) (.map E)) (decA (rndCtx P m s c e b)) env' := by
  cases b
  · exact ctx4_false_any D h hP s c e c0 n1 n2 env
  · have big := hb rfl
    have r : rndCtx P m s c e true = rndC P m s c e true := by simp [rndCtx, big]
    rw [r] at n1 n2 ⊢
    obtain ⟨-, -, hn, -⟩ := rndC_digits P m s c e true hP big
    rw [hn] at n1 n2
    exact ctx4_true_any D h hP s c e big n1 n2 env

end DecimalLaws
