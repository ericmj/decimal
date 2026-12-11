module

public import Lynx
public import Elixir.Decimal.FloatLawsTest
public import Elixir.DecimalLaws
public import DecimalLaws.Common
public import DecimalLaws.Pow10
public import DecimalLaws.FloatBase

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)

namespace DecimalLaws

/-- The test helper `pow2/1` is `2 ^ n` for every natural `n`. -/
theorem nr_pow2 (n : Nat) :
    Elixir.Decimal.FloatLawsTest.«pow2/1» (.integer n) = .ok (.integer ((2 : Int) ^ n)) := by
  induction n with
  | zero => rw [Elixir.Decimal.FloatLawsTest.«pow2/1».eq_def]; rfl
  | succ n ih =>
    rw [Elixir.Decimal.FloatLawsTest.«pow2/1».eq_def]
    split
    · rename_i h; simp at h; omega
    · simp [ih, Int.pow_succ, Int.mul_comm]

theorem nr_max (a b : Int) : Erlang.erlang.«max/2» (.integer a) (.integer b) = .ok (.integer (max a b)) := by
  by_cases h : b ≤ a <;> simp [Erlang.erlang.«max/2», h, Int.isGE_compare] <;> omega

theorem nr_max_nat (a : Int) : ∃ n : Nat, max a 0 = (n : Int) := ⟨(max a 0).toNat, by omega⟩

/-- `compare_scaled/5` on integers compares its two cross products. -/
theorem nr_cs (c e num den p : Int) :
    Elixir.Decimal.FloatLawsTest.«compare_scaled/5» (.integer c) (.integer e) (.integer num) (.integer den)
        (.integer p) =
      .ok (ordAtom (icmp (c * den * 10 ^ (max e 0).toNat * 2 ^ (max (-p) 0).toNat)
        (num * 2 ^ (max p 0).toNat * 10 ^ (max (-e) 0).toNat))) := by
  obtain ⟨a1, h1⟩ := nr_max_nat e
  obtain ⟨a2, h2⟩ := nr_max_nat (-p)
  obtain ⟨a3, h3⟩ := nr_max_nat p
  obtain ⟨a4, h4⟩ := nr_max_nat (-e)
  simp only [Elixir.Decimal.FloatLawsTest.«compare_scaled/5», Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«-/1_integer», nr_max, Lynx.Except.ok_bind, h1, h2, h3, h4, Int.toNat_natCast]
  simp only [test_pow10, nr_pow2, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers»]
  unfold icmp
  generalize c * den * 10 ^ a1 * 2 ^ a2 = L
  generalize num * 2 ^ a3 * 10 ^ a4 = R
  by_cases hlt : L < R
  · simp [hlt, ordAtom]
  · by_cases heq : L = R
    · subst heq; simp [ordAtom]
    · have : R < L := by omega
      simp [hlt, heq, this, ordAtom]

/-- The cross products of `compare_scaled/5` order `c * 10 ^ e` against
`num / den * 2 ^ p`: both sides are multiplied by `den * 10 ^ max(-e, 0) * 2 ^ max(-p, 0)`. -/
theorem nr_order (c : Nat) (e num : Int) (den : Nat) (hden : 0 < den) (p : Int) :
    icmp ((c : Int) * (den : Int) * 10 ^ (max e 0).toNat * 2 ^ (max (-p) 0).toNat)
        (num * 2 ^ (max p 0).toNat * 10 ^ (max (-e) 0).toNat) =
      (if dval c e < (num : Rat) / den * 2 ^ p then .lt
       else if dval c e = (num : Rat) / den * 2 ^ p then .eq else .gt) := by
  obtain ⟨a1, h1⟩ := nr_max_nat e
  obtain ⟨a2, h2⟩ := nr_max_nat (-p)
  obtain ⟨a3, h3⟩ := nr_max_nat p
  obtain ⟨a4, h4⟩ := nr_max_nat (-e)
  simp only [h1, h2, h3, h4, Int.toNat_natCast]
  have t1 : (10 : Rat) ^ e * 10 ^ a4 = 10 ^ a1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]; congr 1; omega
  have t2 : (2 : Rat) ^ p * 2 ^ a2 = 2 ^ a3 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]; congr 1; omega
  have hd : (den : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hden; grind
  have td : (num : Rat) / den * den = num := Rat.div_mul_cancel hd
  have hM : 0 < (den : Rat) * 10 ^ a4 * 2 ^ a2 :=
    Rat.mul_pos (Rat.mul_pos (Rat.natCast_pos.mpr hden) (Rat.pow_pos (by decide))) (Rat.pow_pos (by decide))
  generalize hX : dval c e = X
  generalize hY : (num : Rat) / den * 2 ^ p = Y
  have hL : (((c : Int) * den * 10 ^ a1 * 2 ^ a2 : Int) : Rat) = X * ((den : Rat) * 10 ^ a4 * 2 ^ a2) := by
    rw [← hX]; unfold dval; push_cast; rw [← t1]; grind
  have hR : ((num * 2 ^ a3 * 10 ^ a4 : Int) : Rat) = Y * ((den : Rat) * 10 ^ a4 * 2 ^ a2) := by
    rw [← hY]; push_cast; rw [← t2, ← td]; grind
  generalize (den : Rat) * 10 ^ a4 * 2 ^ a2 = M at hM hL hR
  generalize (c : Int) * den * 10 ^ a1 * 2 ^ a2 = L at hL ⊢
  generalize num * 2 ^ a3 * 10 ^ a4 = R at hR ⊢
  have lt1 : L < R ↔ X < Y := by rw [← Rat.intCast_lt_intCast, hL, hR, Rat.mul_lt_mul_right hM]
  have lt2 : R < L ↔ Y < X := by rw [← Rat.intCast_lt_intCast, hL, hR, Rat.mul_lt_mul_right hM]
  unfold icmp
  by_cases h : X < Y
  · simp [h, lt1.mpr h]
  · by_cases h' : X = Y
    · have : L = R := by have := mt lt1.mp h; have := mt lt2.mp (by grind); omega
      simp [h', this]
    · have : R < L := lt2.mpr (by grind)
      have : ¬L < R := mt lt1.mp h
      simp [h, h', this]; omega

/-- The order of two rationals. -/
def nr_rcmp (x y : Rat) : Ordering := if x < y then .lt else if x = y then .eq else .gt

theorem nr_rcmp_gt {x y : Rat} (h : y < x) : nr_rcmp x y = .gt := by
  unfold nr_rcmp; rw [ite_eq_right (by grind), ite_eq_right (by grind)]

theorem nr_rcmp_lt {x y : Rat} (h : x < y) : nr_rcmp x y = .lt := by
  unfold nr_rcmp; rw [ite_eq_left h]

theorem nr_rcmp_eq {x y : Rat} (h : x = y) : nr_rcmp x y = .eq := by
  unfold nr_rcmp; rw [ite_eq_right (by grind), ite_eq_left h]

/-- `compare_scaled/5` orders `c * 10 ^ e` against `num / den * 2 ^ p`. -/
theorem nr_cmp (c : Nat) (e : Int) (num den : Nat) (hden : 0 < den) (p N D : Int) (hN : N = num)
    (hD : D = den) :
    Elixir.Decimal.FloatLawsTest.«compare_scaled/5» (.integer c) (.integer e) (.integer N) (.integer D)
        (.integer p) =
      .ok (ordAtom (nr_rcmp (dval c e) ((num : Rat) / den * 2 ^ p))) := by
  subst hN hD
  rw [nr_cs, nr_order c e num den hden p]
  rfl

theorem nr_eq_atom (a b : String) :
    Erlang.erlang.«==/2» (.atom a) (.atom b) = .ok (if a = b then Term.true else Term.false) := by
  by_cases h : a = b <;> simp [Erlang.erlang.«==/2», h]

/-- The final check of `nearest?/2`, from the orders of `X` against the two midpoints. -/
theorem nr_final (X lo hi : Rat) (even : Term)
    (hlo : lo < X ∨ (lo = X ∧ even = Term.true)) (hhi : X < hi ∨ (X = hi ∧ even = Term.true)) :
    Lynx.Except.andAlso
      (Lynx.Except.orElse (Erlang.erlang.«==/2» (ordAtom (nr_rcmp X lo)) (.atom "gt"))
        (Lynx.Except.andAlso (Erlang.erlang.«==/2» (ordAtom (nr_rcmp X lo)) (.atom "eq")) (.ok even)))
      (Lynx.Except.orElse (Erlang.erlang.«==/2» (ordAtom (nr_rcmp X hi)) (.atom "lt"))
        (Lynx.Except.andAlso (Erlang.erlang.«==/2» (ordAtom (nr_rcmp X hi)) (.atom "eq")) (.ok even)))
      true = .ok Term.true := by
  rcases hlo with a | ⟨a, ev⟩ <;> rcases hhi with b | ⟨b, ev'⟩
  · simp [nr_rcmp_gt a, nr_rcmp_lt b, ordAtom, nr_eq_atom]
  · simp [nr_rcmp_gt a, nr_rcmp_eq b, ordAtom, nr_eq_atom, ev']
  · simp [nr_rcmp_eq a.symm, nr_rcmp_lt b, ordAtom, nr_eq_atom, ev]
  · simp [nr_rcmp_eq a.symm, nr_rcmp_eq b, ordAtom, nr_eq_atom, ev]

theorem nearest_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (v : FiniteFloat)
    (sign : v.negative = decide (s = -1)) (mid : Mid (dval c e) v) :
    Elixir.Decimal.FloatLawsTest.«nearest?/2» (.tuple #[.integer s, .integer c, .integer e]) (.float v) =
      .ok Term.true := by
  obtain ⟨hexp, hlo, hhi⟩ := mid
  obtain ⟨encoded, h0, h1, h2, h3⟩ := Lynx.Term.Bitstring.floatSegment_fields v
  simp only [Elixir.Decimal.FloatLawsTest.«nearest?/2», h0, h1, h2, h3, Lynx.Except.ok_bind,
    Lynx.Term.Bitstring.extract_some, Lynx.Term.Bitstring.matchEnd_bits, List.length_nil]
  have p52 : Elixir.Decimal.FloatLawsTest.«pow2/1» (.integer 52) = .ok (.integer (2 ^ 52)) := nr_pow2 52
  have hrem : Erlang.erlang.«rem/2» (.integer ((v.fraction.val : Int) + 2 ^ 52)) (.integer 2) =
      .ok (.integer ((fmant v % 2 : Nat) : Int)) := by
    rw [Erlang.erlang.«rem/2_nonneg» _ _ (by omega) (by decide)]; unfold fmant; congr 2; omega
  have hev : fmant v % 2 = 0 →
      (if ((fmant v % 2 : Nat) : Int) = 0 then Term.true else Term.false) = Term.true := by
    intro h; rw [h]; rfl
  have hiC := nr_cmp c e (2 * fmant v + 1) 2 (by decide) ((v.exponent.val : Int) - 1075)
    (2 * ((v.fraction.val : Int) + 2 ^ 52) + 1) 2 (by unfold fmant; omega) rfl
  have hfhi : ((2 * fmant v + 1 : Nat) : Rat) / ((2 : Nat) : Rat) * 2 ^ ((v.exponent.val : Int) - 1075) = fhi v := by
    simp [fhi, fulp]
  rw [hfhi] at hiC
  have hloA (hcond : ¬(v.fraction.val = 0 ∧ 1 < v.exponent.val)) :
      Elixir.Decimal.FloatLawsTest.«compare_scaled/5» (.integer c) (.integer e)
          (.integer (2 * ((v.fraction.val : Int) + 2 ^ 52) - 1)) (.integer 2)
          (.integer ((v.exponent.val : Int) - 1075)) =
        .ok (ordAtom (nr_rcmp (dval c e) (flo v))) := by
    rw [nr_cmp c e (2 * fmant v - 1) 2 (by decide) _ (2 * ((v.fraction.val : Int) + 2 ^ 52) - 1) 2
      (by unfold fmant; omega) rfl]
    simp only [flo, fulp, ite_eq_right hcond]
    rfl
  have hloB (hcond : v.fraction.val = 0 ∧ 1 < v.exponent.val) :
      Elixir.Decimal.FloatLawsTest.«compare_scaled/5» (.integer c) (.integer e)
          (.integer (4 * ((v.fraction.val : Int) + 2 ^ 52) - 1)) (.integer 4)
          (.integer ((v.exponent.val : Int) - 1075)) =
        .ok (ordAtom (nr_rcmp (dval c e) (flo v))) := by
    rw [nr_cmp c e (4 * fmant v - 1) 4 (by decide) _ (4 * ((v.fraction.val : Int) + 2 ^ 52) - 1) 4
      (by unfold fmant; omega) rfl]
    simp only [flo, fulp, hcond, and_self, ite_true]
    rfl
  have h11 : (if v.fraction = 0 then
        Except.ok (if 1 < ((v.exponent.val : Nat) : Int) then Term.atom "true" else Term.atom "false")
      else Except.ok (Term.atom "false") : Except Exception Term) =
      .ok (if v.fraction.val = 0 ∧ 1 < v.exponent.val then .atom "true" else .atom "false") := by
    by_cases hf : v.fraction = 0 <;> by_cases hb : 1 < v.exponent.val <;> simp [hf, hb] <;> omega
  have hexpF : v.exponent ≠ 0 := fun h => hexp (by rw [h]; rfl)
  have fin : ∀ lo : Rat, (lo < dval c e ∨ lo = dval c e ∧ fmant v % 2 = 0) →
      Lynx.Except.andAlso
        (Lynx.Except.orElse (Erlang.erlang.«==/2» (ordAtom (nr_rcmp (dval c e) lo)) (.atom "gt"))
          (Lynx.Except.andAlso (Erlang.erlang.«==/2» (ordAtom (nr_rcmp (dval c e) lo)) (.atom "eq"))
            (.ok (if ((fmant v % 2 : Nat) : Int) = 0 then Term.true else Term.false))))
        (Lynx.Except.orElse (Erlang.erlang.«==/2» (ordAtom (nr_rcmp (dval c e) (fhi v))) (.atom "lt"))
          (Lynx.Except.andAlso (Erlang.erlang.«==/2» (ordAtom (nr_rcmp (dval c e) (fhi v))) (.atom "eq"))
            (.ok (if ((fmant v % 2 : Nat) : Int) = 0 then Term.true else Term.false))))
        true = .ok Term.true := fun lo h =>
    nr_final _ _ _ _ (h.imp_right (And.imp_right hev)) (hhi.imp_right (And.imp_right hev))
  rcases hs with rfl | rfl <;> simp [sign, hexpF] <;> rw [p52] <;>
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«*/2_integers»,
      Erlang.erlang.«-/2_integers», hrem, Erlang.erlang.«==/2_integers», hiC] <;>
    simp only [h11] <;> by_cases hcond : v.fraction.val = 0 ∧ 1 < v.exponent.val
  all_goals first
    | (rw [ite_eq_left hcond]; simp only [Lynx.Except.ok_bind, hloB hcond]
       exact fin _ hlo)
    | (rw [ite_eq_right hcond]; simp only [Lynx.Except.ok_bind, hloA hcond]
       exact fin _ hlo)

end DecimalLaws
