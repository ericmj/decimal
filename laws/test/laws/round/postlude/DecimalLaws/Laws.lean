module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.RoundLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Round

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The laws of `Decimal.round/3`. Each law runs `round/3` through `round_writes`,
which gives its value from any good process dictionary, and the law's check on
that value reduces to arithmetic on `roundM`.
-/

namespace DecimalLaws

open Elixir.Decimal.RoundLawsTest Elixir.DecimalLaws

theorem finite_spec (x : Term) (h : «finite?/1» x = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ x = .tuple #[.integer s, .integer c, .integer e] := by
  unfold «finite?/1» at h
  split at h
  · rename_i a b c
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hb0⟩, hc⟩ := h
    cases b <;> simp [Erlang.erlang.«is_integer/1»] at hb
    cases c <;> simp [Erlang.erlang.«is_integer/1»] at hc
    rename_i n m
    simp only [Erlang.erlang.«>=/2_integers»] at hb0
    have n0 : 0 ≤ n := by by_cases h : 0 ≤ n <;> simp [h] at hb0; exact h
    cases a <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
      Term.Compare.compareStep] at ha
    rename_i a
    refine ⟨a, n.toNat, m, by omega, ?_⟩
    simp [Int.toNat_of_nonneg n0]
  · simp at h

theorem decimal_tuple (s c e : Int) :
    «decimal/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (dec s c e) := id rfl

theorem good_empty : GoodEnv {} := by
  refine ⟨[], ?_⟩
  simp only [ctxVal, lookupCtx, atoms_nil]
  rfl

theorem seq_writes (r : Result Term) (v : Term) (h : Writes r v) : Lynx.sequential r = Lynx.Outcome.ok v := by
  obtain ⟨env', -, hr⟩ := h {} good_empty pure
  unfold Lynx.sequential
  rw [← bind_pure r, hr]
  simp

theorem digits_spec (c : Nat) : «digits/1» (.integer c) = .ok (.integer (ndig c)) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [«digits/1».eq_def]
    by_cases h : c < 10
    · have h' : (c : Int) < 10 := by omega
      have nd : ndig c = 1 := by rw [ndig, ite_eq_left_of_eq_true _ _ (eq_true h)]
      simp only [cmp_lt, h', decide_true, boolT_true, Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok, nd]
      rfl
    · have h' : ¬ (c : Int) < 10 := by omega
      have hdiv : (c : Int) / 10 = ((c / 10 : Nat) : Int) := by omega
      simp only [cmp_lt, h', decide_false, boolT_false, Lynx.Except.guard_ok,
        Erlang.erlang.«div/2_nonneg» _ _ (by omega : (0 : Int) ≤ c) (by omega : (10 : Int) ≠ 0), hdiv,
        ih (c / 10) (by omega), Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»]
      have nd : ndig c = ndig (c / 10) + 1 := by rw [ndig, ite_eq_right_of_eq_false _ _ (eq_false h)]
      rw [nd]; simp; omega

theorem int_ok {t : Term} (h : Erlang.erlang.«is_integer/1» t = .ok Term.true) : ∃ k : Int, t = .integer k := by
  cases t <;> simp [Erlang.erlang.«is_integer/1»] at h
  exact ⟨_, rfl⟩

theorem cmp_true {b : Bool} (h : (Except.ok (boolT b) : Except Exception Term) = .ok Term.true) : b = true := by
  cases b <;> simp_all [boolT]

theorem representable_spec {s c e : Int}
    (h : «representable?/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok Term.true) :
    c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 := by
  simp only [«representable?/1», Term.true, Lynx.Except.andAlso_eq_true, cmp_lt, cmp_ge, cmp_le] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
  have := cmp_true h1; have := cmp_true h2; have := cmp_true h3
  simp only [decide_eq_true_eq] at *
  refine ⟨?_, by omega, by omega⟩
  simpa using ‹c < 10000000000000000000000000000000000›

theorem roundable_spec (x n : Term) (h : «roundable?/2» x n = .ok Term.true) :
    ∃ (s : Int) (c : Nat) (e k : Int), x = .tuple #[.integer s, .integer c, .integer e] ∧ n = .integer k ∧
      (s = 1 ∨ s = -1) ∧ c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 ∧ -6111 ≤ k ∧ k ≤ 6176 ∧
      e + ndig c - 1 + k ≤ 32 := by
  unfold «roundable?/2» at h
  split at h
  · rename_i x0 a b cc
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨⟨hr, hi⟩, h1⟩, h2⟩, hd⟩ := h
    have hf : «finite?/1» (.tuple #[a, b, cc]) = .ok Term.true := by
      unfold «representable?/1» at hr
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at hr
      exact hr.1.1.1
    obtain ⟨s, c, e, hs, hx⟩ := finite_spec _ hf
    simp only [Term.tuple.injEq, List.cons.injEq, and_true] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := int_ok hi
    obtain ⟨r1, r2, r3⟩ := representable_spec hr
    simp only [cmp_ge, cmp_le] at h1 h2
    have h1 := cmp_true h1; have h2 := cmp_true h2
    simp only [digits_spec, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
      cmp_le] at hd
    have hd := cmp_true hd
    simp only [decide_eq_true_eq] at h1 h2 hd
    exact ⟨s, c, e, k, rfl, rfl, hs, by exact_mod_cast r1, r2, r3, h1, h2, hd⟩
  · simp at h

theorem mode_spec (mode : Term)
    (h : (Except.ok (mode.isMember [.atom "down", .atom "half_up", .atom "half_even", .atom "ceiling",
      .atom "floor", .atom "half_down", .atom "up"]) : Except Exception Term) = .ok (.atom "true")) :
    ∃ m : Mode, mode = modeT m := by
  simp only [Except.ok.injEq] at h
  cases mode <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
      Term.Compare.compareStep] at h
  rename_i a
  by_cases a1 : a = "down"; · subst a1; exact ⟨.down, rfl⟩
  by_cases a2 : a = "half_up"; · subst a2; exact ⟨.half_up, rfl⟩
  by_cases a3 : a = "half_even"; · subst a3; exact ⟨.half_even, rfl⟩
  by_cases a4 : a = "ceiling"; · subst a4; exact ⟨.ceiling, rfl⟩
  by_cases a5 : a = "floor"; · subst a5; exact ⟨.floor, rfl⟩
  by_cases a6 : a = "half_down"; · subst a6; exact ⟨.half_down, rfl⟩
  obtain rfl := h a1 a2 a3 a4 a5 a6
  exact ⟨.up, rfl⟩

theorem roundM_bound (m : Mode) (s : Int) (c : Nat) (e n : Int) (hfit : e + ndig c - 1 + n ≤ 32) :
    roundM m s c e (-n) ≤ 10 ^ 33 := by
  have hc := ndig_lt c
  have np := ndig_pos c
  by_cases h : -n ≤ e
  · rw [roundM_le _ _ _ _ _ h]
    have : c * 10 ^ (e - -n).toNat < 10 ^ (ndig c + (e - -n).toNat) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.pos_of_ne_zero (by simp))
    have : 10 ^ (ndig c + (e - -n).toNat) ≤ 10 ^ 33 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rw [roundM_lt _ _ _ _ _ (by omega)]
    generalize hD : (-n - e).toNat = D
    have : 10 ^ ndig c ≤ 10 ^ (33 + D) := Nat.pow_le_pow_right (by omega) (by omega)
    have hq : c / 10 ^ D < 10 ^ 33 := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm, ← Nat.pow_add]; omega
    split <;> omega

theorem requires_spec (x n mode : Term)
    (h : Lynx.Except.andAlso («roundable?/2» x n)
      (Except.ok (mode.isMember [.atom "down", .atom "half_up", .atom "half_even", .atom "ceiling",
        .atom "floor", .atom "half_down", .atom "up"])) true = .ok Term.true) :
    ∃ (s : Int) (c : Nat) (e k : Int) (m : Mode), x = .tuple #[.integer s, .integer c, .integer e] ∧
      n = .integer k ∧ mode = modeT m ∧
      (s = 1 ∨ s = -1) ∧ c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 ∧ -6111 ≤ k ∧ k ≤ 6176 ∧
      e + ndig c - 1 + k ≤ 32 := by
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨s, c, e, k, hx, hn, rest⟩ := roundable_spec x n h.1
  obtain ⟨m, hm⟩ := mode_spec mode h.2
  exact ⟨s, c, e, k, m, hx, hn, hm, rest⟩

theorem round_first (d : Nat) (m : Mode) (s : Int) (c : Nat) (e k : Int) (h1 : -6111 ≤ k) (h2 : k ≤ 6176)
    (hfit : e + ndig c - 1 + k ≤ 32) :
    Writes (Elixir.Decimal.«round/3» (Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (dec s c e)
      (.integer k) (modeT m)) (dec s (roundM m s c e (-k)) (-k)) :=
  round_writes _ (Dispatcher.ofTable Erlang.program.fun_table d) rfl m s c e k h1 h2 (by omega)
    (by have := roundM_bound m s c e k hfit; have : (10 : Nat) ^ 33 < 10 ^ 34 := by decide
        omega)

theorem round_exponent (x n mode : Term)
    (requires : «round_exponent:requires/3» x n mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «round_exponent:ensures/3» Erlang.program.fun_table depth x n mode) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨s, c, e, k, m, rfl, rfl, rfl, -, -, -, -, h1, h2, hfit⟩ := requires_spec x n mode requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «round_exponent:ensures/3», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (round_first d m s c e k h1 h2 hfit)
  simp [dec_keys_exp]
  exact writes_ok _

theorem ndig_le_34 (R : Nat) (h : R ≤ 10 ^ 33) : ndig R ≤ 34 := by
  by_cases R0 : R = 0
  · subst R0
    have : ndig 0 = 1 := by rw [ndig, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    omega
  · have : R < 10 ^ 34 := by have : (10 : Nat) ^ 33 < 10 ^ 34 := by decide
                             omega
    exact (lt_pow_iff R 34 (by omega)).mp this

theorem round_again (d : Nat) (m : Mode) (s : Int) (R : Nat) (k : Int) (h1 : -6111 ≤ k) (h2 : k ≤ 6176)
    (hR : R ≤ 10 ^ 33) :
    Writes (Elixir.Decimal.«round/3» (Dispatcher.ofTable Erlang.program.fun_table (d + 1)) (dec s R (-k))
      (.integer k) (modeT m)) (dec s R (-k)) := by
  have w := round_writes (Dispatcher.ofTable Erlang.program.fun_table (d + 1))
    (Dispatcher.ofTable Erlang.program.fun_table d) rfl m s R (-k) k h1 h2
    (by have := ndig_le_34 R hR; omega)
    (by rw [roundM_le _ _ _ _ _ (by omega)]; simp; have : (10 : Nat) ^ 33 < 10 ^ 34 := by decide
        omega)
  rw [roundM_le _ _ _ _ _ (by omega)] at w
  simpa using w

theorem round_idempotent (x n mode : Term)
    (requires : «round_idempotent:requires/3» x n mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «round_idempotent:ensures/3» Erlang.program.fun_table depth x n mode) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨s, c, e, k, m, rfl, rfl, rfl, -, -, -, -, h1, h2, hfit⟩ := requires_spec x n mode requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «round_idempotent:ensures/3», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (round_first d m s c e k h1 h2 hfit)
  apply writes_bind (round_again d m s _ k h1 h2 (roundM_bound m s c e k hfit))
  apply writes_bind (round_first d m s c e k h1 h2 hfit)
  simp
  exact writes_ok _

theorem test_pow10 (n : Nat) : «pow10/1» (.integer n) = .ok (.integer ((10 : Int) ^ n)) := by
  induction n with
  | zero => rw [«pow10/1».eq_def]; rfl
  | succ n ih =>
    rw [«pow10/1».eq_def]
    split
    · rename_i h; simp at h; omega
    · simp [ih, Int.pow_succ, Int.mul_comm]

theorem signed_spec (s c e b : Int) (h : b ≤ e) :
    «signed/2» (dec s c e) (.integer b) = .ok (.integer (s * c * 10 ^ (e - b).toNat)) := by
  obtain ⟨j, hj⟩ : ∃ j : Nat, e - b = j := ⟨(e - b).toNat, by omega⟩
  simp [«signed/2», dec_keys4, hj, test_pow10]

theorem aligned_spec (s1 c1 e1 s2 c2 e2 n : Int) (h : min e1 e2 ≤ -n) :
    «aligned/3» (dec s1 c1 e1) (dec s2 c2 e2) (.integer n) =
      .ok (.tuple #[.integer (s1 * c1 * 10 ^ (e1 - min e1 e2).toNat),
        .integer (s2 * c2 * 10 ^ (e2 - min e1 e2).toNat), .integer (10 ^ (-n - min e1 e2).toNat)]) := by
  obtain ⟨j, hj⟩ : ∃ j : Nat, -n - min e1 e2 = j := ⟨(-n - min e1 e2).toNat, by omega⟩
  simp [«aligned/3», dec_keys_struct_exp, min_int, signed_spec _ _ _ _ (Int.min_le_left e1 e2),
    signed_spec _ _ _ _ (Int.min_le_right e1 e2), hj, test_pow10]

theorem within_unit_eval (s1 c1 e1 s2 c2 e2 n : Int) (h : min e1 e2 ≤ -n) :
    «within_unit?/3» (dec s1 c1 e1) (dec s2 c2 e2) (.integer n) =
      .ok (boolT (decide (((s1 * c1 * 10 ^ (e1 - min e1 e2).toNat - s2 * c2 * 10 ^ (e2 - min e1 e2).toNat).natAbs : Int) <
        10 ^ (-n - min e1 e2).toNat))) := by
  simp [«within_unit?/3», aligned_spec _ _ _ _ _ _ _ h, Erlang.erlang.«abs/1», cmp_lt, boolT]

theorem roundM_lt_split (m : Mode) (s : Int) (c : Nat) (e t : Int) (h : e < t) :
    (incM m s (c / 10 ^ (t - e).toNat) (c % 10 ^ (t - e).toNat) (10 ^ (t - e).toNat) = false ∧
      roundM m s c e t * 10 ^ (t - e).toNat + c % 10 ^ (t - e).toNat = c) ∨
    (incM m s (c / 10 ^ (t - e).toNat) (c % 10 ^ (t - e).toNat) (10 ^ (t - e).toNat) = true ∧
      roundM m s c e t * 10 ^ (t - e).toNat + c % 10 ^ (t - e).toNat = c + 10 ^ (t - e).toNat ∧
      0 < c % 10 ^ (t - e).toNat) := by
  rw [roundM_lt _ _ _ _ _ h]
  have hdm := Nat.div_add_mod c (10 ^ (t - e).toNat)
  have hU : 0 < 10 ^ (t - e).toNat := Nat.pos_of_ne_zero (by simp)
  generalize hb : incM m s (c / 10 ^ (t - e).toNat) (c % 10 ^ (t - e).toNat) (10 ^ (t - e).toNat) = b
  have hpos := incM_pos m s (c / 10 ^ (t - e).toNat) (c % 10 ^ (t - e).toNat) (10 ^ (t - e).toNat) hU
  rw [hb] at hpos
  generalize c / 10 ^ (t - e).toNat = q at hdm
  generalize c % 10 ^ (t - e).toNat = ρ at hdm hpos ⊢
  generalize 10 ^ (t - e).toNat = U at hdm hU ⊢
  cases b
  · left; simp; rw [Nat.mul_comm]; omega
  · right; simp only [ite_true, true_and]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q U]
    exact ⟨by omega, hpos rfl⟩

theorem round_within_unit (x n mode : Term)
    (requires : «round_within_unit:requires/3» x n mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «round_within_unit:ensures/3» Erlang.program.fun_table depth x n mode) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨s, c, e, k, m, rfl, rfl, rfl, hs, -, -, -, h1, h2, hfit⟩ := requires_spec x n mode requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «round_within_unit:ensures/3», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (round_first d m s c e k h1 h2 hfit)
  simp only [decimal_tuple, ofExcept_ok_bind, within_unit_eval _ _ _ _ _ _ _ (Int.min_le_left _ _)]
  suffices hv : ((s * (roundM m s c e (-k) : Nat) * 10 ^ (-k - min (-k) e).toNat -
      s * (c : Int) * 10 ^ (e - min (-k) e).toNat).natAbs : Int) < 10 ^ (-k - min (-k) e).toNat by
    simp only [hv, decide_true, boolT_true, Result.ofExcept_ok]
    exact writes_ok _
  by_cases h : -k ≤ e
  · rw [show min (-k) e = -k by omega, roundM_le _ _ _ _ _ h]
    simp [Int.mul_assoc]
  · rw [show min (-k) e = e by omega]
    have hlt : c % 10 ^ (-k - e).toNat < 10 ^ (-k - e).toNat := Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))
    have cast : ((10 : Int) ^ (-k - e).toNat) = ((10 ^ (-k - e).toNat : Nat) : Int) := by simp
    simp only [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one, cast, Int.mul_assoc, ← Int.natCast_mul]
    have split := roundM_lt_split m s c e (-k) (by omega)
    generalize roundM m s c e (-k) * 10 ^ (-k - e).toNat = Y at split ⊢
    generalize c % 10 ^ (-k - e).toNat = ρ at split hlt ⊢
    generalize 10 ^ (-k - e).toNat = U at split hlt ⊢
    rcases hs with rfl | rfl <;> rcases split with ⟨-, hr⟩ | ⟨-, hr, hp⟩ <;> simp <;> omega

theorem incM_half (m : Mode) (hm : m = .half_up ∨ m = .half_even ∨ m = .half_down) (s : Int) (q ρ U : Nat) :
    (incM m s q ρ U = false → 2 * ρ ≤ U) ∧ (incM m s q ρ U = true → U ≤ 2 * ρ) := by
  rcases hm with rfl | rfl | rfl <;> simp [incM] <;> omega

theorem within_half_unit_eval (s1 c1 e1 s2 c2 e2 n : Int) (h : min e1 e2 ≤ -n) :
    «within_half_unit?/3» (dec s1 c1 e1) (dec s2 c2 e2) (.integer n) =
      .ok (boolT (decide (2 * ((s1 * c1 * 10 ^ (e1 - min e1 e2).toNat -
        s2 * c2 * 10 ^ (e2 - min e1 e2).toNat).natAbs : Int) ≤ 10 ^ (-n - min e1 e2).toNat))) := by
  simp [«within_half_unit?/3», aligned_spec _ _ _ _ _ _ _ h, Erlang.erlang.«abs/1», cmp_le, boolT]

theorem round_within_half_unit (x n mode : Term)
    (requires : «round_within_half_unit:requires/3» x n mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «round_within_half_unit:ensures/3» Erlang.program.fun_table depth x n mode) =
        Lynx.Outcome.ok Term.true := by
  have r := requires
  simp only [«round_within_half_unit:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at r
  obtain ⟨s, c, e, k, m, rfl, rfl, rfl, hs, -, -, -, h1, h2, hfit⟩ :=
    requires_spec x n mode (by simp only [Term.true, Lynx.Except.andAlso_eq_true]; exact r.1)
  have hm : m = .half_up ∨ m = .half_even ∨ m = .half_down := by
    have := r.2
    cases m <;> simp [modeT, Term.isMember, atom_equalExact] at this ⊢
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «round_within_half_unit:ensures/3», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (round_first d m s c e k h1 h2 hfit)
  simp only [decimal_tuple, ofExcept_ok_bind, within_half_unit_eval _ _ _ _ _ _ _ (Int.min_le_left _ _)]
  suffices hv : 2 * ((s * (roundM m s c e (-k) : Nat) * 10 ^ (-k - min (-k) e).toNat -
      s * (c : Int) * 10 ^ (e - min (-k) e).toNat).natAbs : Int) ≤ 10 ^ (-k - min (-k) e).toNat by
    simp only [hv, decide_true, boolT_true, Result.ofExcept_ok]
    exact writes_ok _
  by_cases h : -k ≤ e
  · rw [show min (-k) e = -k by omega, roundM_le _ _ _ _ _ h]
    simp [Int.mul_assoc]
  · rw [show min (-k) e = e by omega]
    have hlt : c % 10 ^ (-k - e).toNat < 10 ^ (-k - e).toNat := Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))
    have cast : ((10 : Int) ^ (-k - e).toNat) = ((10 ^ (-k - e).toNat : Nat) : Int) := by simp
    simp only [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one, cast, Int.mul_assoc, ← Int.natCast_mul]
    have split := roundM_lt_split m s c e (-k) (by omega)
    have half := incM_half m hm s (c / 10 ^ (-k - e).toNat) (c % 10 ^ (-k - e).toNat) (10 ^ (-k - e).toNat)
    generalize incM m s (c / 10 ^ (-k - e).toNat) (c % 10 ^ (-k - e).toNat) (10 ^ (-k - e).toNat) = b at split half
    generalize roundM m s c e (-k) * 10 ^ (-k - e).toNat = Y at split ⊢
    generalize c % 10 ^ (-k - e).toNat = ρ at split hlt half ⊢
    generalize 10 ^ (-k - e).toNat = U at split hlt half ⊢
    rcases hs with rfl | rfl <;> rcases split with ⟨rfl, hr⟩ | ⟨rfl, hr, hp⟩ <;>
      simp at half ⊢ <;> omega

theorem writes_dec (P : Prop) [Decidable P] (h : P) :
    Writes (Result.ofExcept (.ok (boolT (decide P)))) Term.true := by
  simp only [h, decide_true, boolT_true, Result.ofExcept_ok]
  exact writes_ok _

theorem round_direction (x n mode : Term)
    (requires : «round_direction:requires/3» x n mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «round_direction:ensures/3» Erlang.program.fun_table depth x n mode) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨s, c, e, k, m, rfl, rfl, rfl, hs, -, -, -, h1, h2, hfit⟩ := requires_spec x n mode requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «round_direction:ensures/3», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (round_first d m s c e k h1 h2 hfit)
  have al := aligned_spec s (roundM m s c e (-k)) (-k) s c e k (Int.min_le_left _ _)
  obtain ⟨m', hm'⟩ : ∃ m', m' = m := ⟨m, rfl⟩
  cases m <;>
    simp only [decimal_tuple, ofExcept_ok_bind, «rounded_toward?/3», dec_keys_exp, Lynx.Except.pure_eq_ok,
      Lynx.Except.ok_bind, Erlang.erlang.«-/1_integer», Int.neg_neg, al, modeT, Erlang.erlang.«abs/1», cmp_le, cmp_ge]
  all_goals first
    | apply writes_dec
    | (split
       all_goals first
         | (rename_i heq; simp at heq; done)
         | (simp only [Result.ofExcept_ok]; exact writes_ok _))
  all_goals
    by_cases h : -k ≤ e
    · rw [show min (-k) e = -k by omega, roundM_le _ _ _ _ _ h]
      simp [Int.mul_assoc]
    rw [show min (-k) e = e by omega]
    have hlt : c % 10 ^ (-k - e).toNat < 10 ^ (-k - e).toNat := Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))
    have cast : ((10 : Int) ^ (-k - e).toNat) = ((10 ^ (-k - e).toNat : Nat) : Int) := by simp
    simp only [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one, cast, Int.mul_assoc, ← Int.natCast_mul]
    have split := roundM_lt_split m' s c e (-k) (by omega)
    subst hm'
    generalize hb : incM _ s (c / 10 ^ (-k - e).toNat) (c % 10 ^ (-k - e).toNat) (10 ^ (-k - e).toNat) = b at split
    simp only [incM] at hb
    generalize roundM _ s c e (-k) * 10 ^ (-k - e).toNat = Y at split ⊢
    generalize c % 10 ^ (-k - e).toNat = ρ at split hlt hb ⊢
    generalize 10 ^ (-k - e).toNat = U at split hlt hb ⊢
    rcases hs with rfl | rfl <;> rcases split with ⟨rfl, hr⟩ | ⟨rfl, hr, hp⟩ <;>
      simp at hb ⊢ <;> omega

end DecimalLaws
