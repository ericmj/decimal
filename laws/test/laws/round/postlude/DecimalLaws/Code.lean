module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Pure
public import DecimalLaws.Model

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The pure helpers of `round/3`: `drop_digits/3` splits a coefficient into the
quotient by `10 ^ d`, the first dropped digit and whether the rest is nonzero,
and `increment?/5` on those decides what `incM` decides on the quotient and
the remainder.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem split_digits_spec (c d : Nat) (hd : 1 ≤ d) :
    «split_digits/3» (.integer c) (.integer d) (.atom "false") =
      .ok (.tuple #[.integer (c / 10 ^ d : Nat), .integer (c % 10 ^ d / 10 ^ (d - 1) : Nat),
        boolT (decide (c % 10 ^ (d - 1) ≠ 0))]) := by
  rw [«split_digits/3».eq_def]
  split
  · rename_i h; simp at h; omega
  · rename_i h
    simp at h
    have d1 : d = 1 := by omega
    subst d1
    simp [div_nat, rem_nat, boolT, Nat.mod_one]
  · rename_i h0 h1
    have h0' : d ≠ 0 := fun h => h0 (by rw [h]; rfl)
    have h1' : d ≠ 1 := fun h => h1 (by rw [h]; rfl)
    obtain ⟨m, rfl⟩ : ∃ m : Nat, d = m + 1 := ⟨d - 1, by omega⟩
    have p := pow10_nat m
    simp only [Erlang.erlang.«-/2_integers», show ((m + 1 : Nat) : Int) - 1 = (m : Int) by omega, p,
      Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers»]
    have pos : 0 < 10 ^ m := Nat.pos_of_ne_zero (by simp)
    have e1 : ((10:Int) ^ m * 10) = ((10 ^ m * 10 : Nat) : Int) := by simp
    have e2 : ((10:Int) ^ m) = ((10 ^ m : Nat) : Int) := by simp
    rw [e1, div_nat _ _ (by omega), rem_nat _ _ (by omega), e2]
    simp only [Lynx.Except.ok_bind, div_nat _ _ (by omega : 10 ^ m ≠ 0), rem_nat _ _ (by omega : 10 ^ m ≠ 0),
      Lynx.Except.pure_eq_ok, cmp_ne, boolT_false, Lynx.Except.orElse_false]
    have mm : c % (10 ^ m * 10) % 10 ^ m = c % 10 ^ m := Nat.mod_mul_right_mod _ _ _
    have pw : 10 ^ (m + 1) = 10 ^ m * 10 := by rw [Nat.pow_succ]
    simp only [mm, pw, Nat.add_sub_cancel]
    congr 3
    by_cases z : c % 10 ^ m = 0
    · simp [z, boolT]
    · simp [z, boolT]; exact_mod_cast z

theorem drop_digits_spec (c d : Nat) (pos : 0 < c) (hd : 1 ≤ d) :
    «drop_digits/3» (.integer c) (.integer d) (.atom "false") =
      .ok (.tuple #[.integer (c / 10 ^ d : Nat), .integer (c % 10 ^ d / 10 ^ (d - 1) : Nat),
        boolT (decide (c % 10 ^ (d - 1) ≠ 0))]) := by
  rw [«drop_digits/3»]
  simp only [coef_length_nat, Lynx.Except.ok_bind, cmp_gt]
  by_cases big : (ndig c : Int) < d
  · have lt := ndig_lt c
    have mono : 10 ^ ndig c ≤ 10 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have mono2 : 10 ^ (d - 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    have q0 : c / 10 ^ d = 0 := Nat.div_eq_of_lt (by omega)
    have r0 : c % 10 ^ d = c := Nat.mod_eq_of_lt (by omega)
    have g0 : c / 10 ^ (d - 1) = 0 := Nat.div_eq_of_lt (by omega)
    have s0 : c % 10 ^ (d - 1) = c := Nat.mod_eq_of_lt (by omega)
    simp [big, q0, r0, g0, s0, boolT]
    omega
  · simp only [big, decide_false, boolT_false]
    exact split_digits_spec c d hd

/-- The atom of a rounding mode. -/
def modeT : Mode → Term
  | .down => .atom "down"
  | .half_up => .atom "half_up"
  | .half_even => .atom "half_even"
  | .ceiling => .atom "ceiling"
  | .floor => .atom "floor"
  | .half_down => .atom "half_down"
  | .up => .atom "up"

theorem orElse_bool' (a b bb : Bool) :
    Lynx.Except.orElse (.ok (boolT a)) (.ok (boolT b)) bb = .ok (boolT (a || b)) := by
  cases a <;> cases b <;> rfl

theorem andAlso_bool' (a b bb : Bool) :
    Lynx.Except.andAlso (.ok (boolT a)) (.ok (boolT b)) bb = .ok (boolT (a && b)) := by
  cases a <;> cases b <;> rfl

theorem digit_cases (g : Nat) (hg : g < 10) :
    g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 := by omega

macro "bool_fin" : tactic => `(tactic| (
  congr 1; apply congrArg boolT; rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]))

theorem increment_digits (m : Mode) (s : Int) (q g r P : Nat) (hP : 0 < P) (hg : g < 10) (hr : r < P) :
    «increment?/5» (modeT m) (.integer s) (.integer q) (.integer g) (boolT (decide (r ≠ 0))) =
      .ok (boolT (incM m s q (P * g + r) (P * 10))) := by
  cases m
  · rfl
  · simp only [modeT, «increment?/5», cmp_ge, incM]
    bool_fin
    rcases digit_cases g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · by_cases g5 : g = 5
    · subst g5
      rw [show ((5 : Nat) : Int) = 5 from rfl]
      have hrem : Erlang.erlang.«rem/2» (.integer (q : Int)) (.integer 2) = .ok (.integer ((q % 2 : Nat) : Int)) := by
        rw [Erlang.erlang.«rem/2_nonneg» _ _ (by omega) (by omega)]; simp
      simp only [modeT, «increment?/5», incM, Lynx.Except.pure_eq_ok, hrem,
        Lynx.Except.ok_bind, cmp_eq, orElse_bool']
      bool_fin
      omega
    · rw [«increment?/5».eq_def]
      simp only [modeT]
      split <;> (try simp_all)
      case h_6 => omega
      case h_7 =>
        have key : decide (5 < (g : Int)) = incM Mode.half_even s q (P * g + r) (P * 10) := by
          simp only [incM]; rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          rcases digit_cases g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [← key]; by_cases h : 5 < (g : Int) <;> simp [h, boolT]
  · simp only [modeT, «increment?/5», incM, cmp_eq, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool', andAlso_bool']
    bool_fin
    rcases digit_cases g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [modeT, «increment?/5», incM, cmp_eq, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool', andAlso_bool']
    bool_fin
    rcases digit_cases g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [modeT, «increment?/5», incM, cmp_eq, cmp_gt, Lynx.Except.pure_eq_ok, orElse_bool', andAlso_bool']
    bool_fin
    rcases digit_cases g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [modeT, «increment?/5», incM, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool']
    bool_fin
    rcases digit_cases g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem increment_spec (m : Mode) (s : Int) (c d : Nat) (hd : 1 ≤ d) :
    «increment?/5» (modeT m) (.integer s) (.integer ((c / 10 ^ d : Nat) : Int))
        (.integer ((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int)) (boolT (decide (c % 10 ^ (d - 1) ≠ 0))) =
      .ok (boolT (incM m s (c / 10 ^ d) (c % 10 ^ d) (10 ^ d))) := by
  have hU : 10 ^ d = 10 ^ (d - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
  have hP : 0 < 10 ^ (d - 1) := Nat.pos_of_ne_zero (by simp)
  have hr : c % 10 ^ (d - 1) = c % 10 ^ d % 10 ^ (d - 1) := by rw [hU, Nat.mod_mul_right_mod]
  have hρ : c % 10 ^ d = 10 ^ (d - 1) * (c % 10 ^ d / 10 ^ (d - 1)) + c % 10 ^ d % 10 ^ (d - 1) :=
    (Nat.div_add_mod _ _).symm
  have hg : c % 10 ^ d / 10 ^ (d - 1) < 10 := by
    apply Nat.div_lt_of_lt_mul
    rw [← hU]
    exact Nat.mod_lt _ (by omega)
  have := increment_digits m s (c / 10 ^ d) (c % 10 ^ d / 10 ^ (d - 1)) (c % 10 ^ d % 10 ^ (d - 1))
    (10 ^ (d - 1)) hP hg (Nat.mod_lt _ hP)
  rw [← hρ, ← hU, ← hr] at this
  exact this

theorem dec_struct (s c e : Int) :
    Term.map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "sign", .integer s),
      (.atom "coef", .integer c), (.atom "exp", .integer e)] = dec s c e := rfl

theorem do_round_eq (m : Mode) (s : Int) (c : Nat) (e : Int) :
    «do_round/5» (.integer s) (.integer c) (.integer e) (.integer e) (modeT m) =
      .ok (.tuple #[dec s c e, .nil, .atom "nil"]) := by
  simp [«do_round/5», dec]

theorem do_round_gt (m : Mode) (s : Int) (c : Nat) (e t : Int) (h : t < e) :
    «do_round/5» (.integer s) (.integer c) (.integer e) (.integer t) (modeT m) =
      .ok (.tuple #[dec s (c * 10 ^ (e - t).toNat : Nat) t, .nil, .integer (ndig c + (e - t).toNat : Nat)]) := by
  have ne : ¬ e = t := by omega
  obtain ⟨k, hk⟩ : ∃ k : Nat, e - t = k := ⟨(e - t).toNat, by omega⟩
  rw [«do_round/5»]
  simp only [cmp_eq, ne, decide_false, boolT_false, Lynx.Except.ok_bind, cmp_gt, h, decide_true, boolT_true,
    Erlang.erlang.«-/2_integers», hk, pow10_nat, Erlang.erlang.«*/2_integers», coef_length_nat,
    Erlang.erlang.«+/2_integers», Lynx.Except.pure_eq_ok, dec_struct, Int.toNat_natCast]
  push_cast; rfl

theorem lost_spec (c d : Nat) (hd : 1 ≤ d) :
    (!decide (((c % 10 ^ d / 10 ^ (d - 1) : Nat) : Int) = 0) || decide (c % 10 ^ (d - 1) ≠ 0)) =
      decide (c % 10 ^ d ≠ 0) := by
  have hU : 10 ^ d = 10 ^ (d - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
  have hP : 0 < 10 ^ (d - 1) := Nat.pos_of_ne_zero (by simp)
  have hr : c % 10 ^ (d - 1) = c % 10 ^ d % 10 ^ (d - 1) := by rw [hU, Nat.mod_mul_right_mod]
  have hρ : c % 10 ^ d = 10 ^ (d - 1) * (c % 10 ^ d / 10 ^ (d - 1)) + c % 10 ^ d % 10 ^ (d - 1) :=
    (Nat.div_add_mod _ _).symm
  generalize c % 10 ^ d / 10 ^ (d - 1) = g at hρ ⊢
  rw [hr]
  generalize c % 10 ^ d % 10 ^ (d - 1) = r at hρ ⊢
  generalize c % 10 ^ d = ρ at hρ ⊢
  generalize 10 ^ (d - 1) = P at hρ hP
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  by_cases g0 : g = 0
  · subst g0; simp at hρ; omega
  · have : P ≤ P * g := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem do_round_lt (m : Mode) (s : Int) (c : Nat) (pos : 0 < c) (e t : Int) (h : e < t) :
    «do_round/5» (.integer s) (.integer c) (.integer e) (.integer t) (modeT m) =
      .ok (.tuple #[dec s (c / 10 ^ (t - e).toNat +
          (if incM m s (c / 10 ^ (t - e).toNat) (c % 10 ^ (t - e).toNat) (10 ^ (t - e).toNat) then 1 else 0) : Nat) t,
        atoms (if c % 10 ^ (t - e).toNat = 0 then [] else ["inexact", "rounded"]), .atom "nil"]) := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, t - e = d := ⟨(t - e).toNat, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have ne : ¬ e = t := by omega
  have ng : ¬ t < e := by omega
  rw [«do_round/5»]
  simp only [cmp_eq, ne, decide_false, boolT_false, Lynx.Except.ok_bind, cmp_gt, ng,
    Erlang.erlang.«-/2_integers», hd, drop_digits_spec c d pos hd1, increment_spec m s c d hd1, guard_member_bool,
    Int.toNat_natCast, cmp_ne, Lynx.Except.pure_eq_ok, orElse_bool, lost_spec c d hd1, isMember_bool]
  generalize incM m s (c / 10 ^ d) (c % 10 ^ d) (10 ^ d) = b
  by_cases z : c % 10 ^ d = 0
  · cases b <;> simp [z, Lynx.Except.guard_ok, dec, boolT, atoms]
  · cases b <;> simp [z, Lynx.Except.guard_ok, dec, boolT, atoms]

theorem eq_int_atom (n : Int) (a : String) :
    Erlang.erlang.«==/2» (.integer n) (.atom a) = .ok Term.false := by
  simp only [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.fuel]
  simp [Term.compare, Term.Compare.compareStep]

theorem exponent_in_range_ok (t : Int) (F : Term) (h1 : -6176 ≤ t) (h2 : t ≤ 6144) :
    «exponent_in_range?/2» (.integer t) (ctxF F) = .ok (.atom "true") := by
  simp [«exponent_in_range?/2», ctx_keys_emax_emin, eq_int_atom, etiny_ctx, cmp_ge, cmp_le, h1, h2, Term.false]

theorem quantize_ok (a t : Int) (F : Term) (h1 : a ≤ 6144) (h2 : a - t + 1 ≤ 34) :
    «quantize_invalid/3» (.integer a) (.integer t) (ctxF F) = .ok (.atom "nil") := by
  have n1 : ¬ (6144 : Int) < a := by omega
  have n2 : ¬ (34 : Int) < a - t + 1 := by omega
  simp [«quantize_invalid/3», ctx_keys_struct, ctx_keys_emax, ctx_keys_precision, above_emax_int, n1, n2,
    ne_atoms, cmp_gt, boolT]

end DecimalLaws
