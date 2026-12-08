module

public import Lynx
public import Elixir.DecimalLaws
public import Elixir.Decimal.SignalsLawsTest
public import DecimalLaws.Pow10
public import DecimalLaws.Representable
public import DecimalLaws.SigFlags

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The helpers of the flags laws as arithmetic: `rounded/1` is `rndL` at the
default precision and rounding, `normal?/1` bounds a representable decimal's
adjusted exponent by emin, `adjusted/1` is the adjusted exponent, and
`expected_flags/1` lists the flags `context/4` records for an exact value
(`expected_spec`). The flags of an operand followed by some digits it stands
for, with a sticky bit for them, are those of the digits (`flagsC_tail`).
-/

namespace DecimalLaws

open Elixir.Decimal.SignalsLawsTest

theorem test_digitsS (c : Nat) : Elixir.DecimalLaws.«digits/1» (.integer c) = .ok (.integer (ndig c)) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [Elixir.DecimalLaws.«digits/1».eq_def]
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

theorem rounded_specS (s : Int) (c : Nat) (e : Int) :
    Elixir.DecimalLaws.«rounded/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer (rndL 34 .half_up s c e).1, .integer (rndL 34 .half_up s c e).2.1,
        .integer (rndL 34 .half_up s c e).2.2]) := by
  rw [Elixir.DecimalLaws.«rounded/1»]
  simp only [test_digitsS, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», cmp_gt]
  unfold rndL incL
  by_cases big : 34 < ndig c
  · have big' : (0 : Int) < ndig c - 34 := by omega
    obtain ⟨d, hd⟩ : ∃ d : Nat, (ndig c : Int) - 34 = d := ⟨ndig c - 34, by omega⟩
    have hd' : ndig c - 34 = d := by omega
    rw [hd] at big' ⊢
    have pd := pow10_posA d
    have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
    simp only [big', decide_true, boolT_true, Lynx.Except.guard_ok, test_pow10, e10, div_nat c (10 ^ d) (by omega),
      rem_nat c (10 ^ d) (by omega), Erlang.erlang.«*/2_integers», cmp_ge, ite_true, big, hd', Lynx.Except.ok_bind]
    by_cases up : 10 ^ d ≤ 2 * (c % 10 ^ d)
    · have up' : ((10 ^ d : Nat) : Int) ≤ 2 * ((c % 10 ^ d : Nat) : Int) := by exact_mod_cast up
      simp only [up', up, decide_true, boolT_true, ite_true, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        Erlang.erlang.«+/2_integers», cmp_eq]
      by_cases top : c / 10 ^ d + 1 = 10 ^ 34
      · have top' : ((c / 10 ^ d : Nat) : Int) + 1 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
      · have top' : ¬ ((c / 10 ^ d : Nat) : Int) + 1 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
    · have up' : ¬ ((10 ^ d : Nat) : Int) ≤ 2 * ((c % 10 ^ d : Nat) : Int) := by exact_mod_cast up
      simp only [up', up, decide_false, boolT_false, ite_false, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        Erlang.erlang.«+/2_integers», cmp_eq]
      by_cases top : c / 10 ^ d + 0 = 10 ^ 34
      · have top' : ((c / 10 ^ d : Nat) : Int) + 0 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
      · have top' : ¬ ((c / 10 ^ d : Nat) : Int) + 0 = 10000000000000000000000000000000000 := by
          simp only [Nat.reducePow] at top; omega
        simp only [top', decide_true, decide_false, boolT_true, boolT_false]
        simp only [Nat.reducePow, Nat.add_zero] at top
        simp [top]
  · have big' : ¬ (0 : Int) < ndig c - 34 := by omega
    have big'' : ¬ (34 : Int) < ndig c := by omega
    simp [big', big'', big, boolT, Lynx.Except.guard_ok]

theorem normal_specS {x : Term} (h : Elixir.DecimalLaws.«normal?/1» x = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, c < 10 ^ 34 ∧ e ≤ 6111 ∧ x = .tuple #[.integer s, .integer c, .integer e] := by
  unfold Elixir.DecimalLaws.«normal?/1» at h
  split at h
  · simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨hr, -⟩ := h
    obtain ⟨s, c, e, -, r1, -, r3, hx⟩ := representable_spec hr
    exact ⟨s, c, e, r1, r3, hx⟩
  · simp at h

theorem adjusted_spec (s : Int) (c : Nat) (e : Int) :
    «adjusted/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (.integer (e + ndig c - 1)) := by
  simp [«adjusted/1», test_digitsS]

theorem expected_spec (s : Int) (c : Nat) (e : Int) :
    «expected_flags/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (atoms (flagsC c false)) := by
  rw [«expected_flags/1»]
  simp only [test_digitsS, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», cmp_gt]
  unfold flagsC
  by_cases big : 34 < ndig c
  · obtain ⟨d, hd⟩ : ∃ d : Nat, (ndig c : Int) - 34 = d := ⟨ndig c - 34, by omega⟩
    have hd' : ndig c - 34 = d := by omega
    have big' : (0 : Int) < d := by omega
    have pd := pow10_posA d
    have e10 : ((10 : Int) ^ d) = ((10 ^ d : Nat) : Int) := by simp
    simp only [hd, big', decide_true, boolT_true, Lynx.Except.guard_ok, test_pow10, e10,
      rem_nat c (10 ^ d) (by omega), Lynx.Except.ok_bind, cmp_eq, big, ite_true, hd', Bool.false_or, lostSig]
    by_cases z : c % 10 ^ d = 0
    · have z'' : (c : Int) % 10 ^ d = 0 := by
        have : ((c % 10 ^ d : Nat) : Int) = 0 := by omega
        rw [← this]; push_cast; rfl
      simp [z, z'', boolT, atoms]
    · have z'' : ¬ (c : Int) % 10 ^ d = 0 := by
        have z' : ¬ ((c % 10 ^ d : Nat) : Int) = 0 := by omega
        intro h; apply z'; rw [← h]; push_cast; rfl
      simp [z, z'', boolT, atoms]
  · have big' : ¬ (0 : Int) < ndig c - 34 := by omega
    simp only [big', decide_false, boolT_false, Lynx.Except.guard_ok, big, ite_false, atoms_nil]
    rfl

theorem sort_flags (c : Nat) (b : Bool) :
    Erlang.lists.«sort/1» (atoms (flagsC c b)) = .ok (atoms (flagsC c b)) := by
  unfold flagsC lostSig
  split
  · split
    · show Erlang.lists.«sort/1» (.cons (.atom "inexact") (.cons (.atom "rounded") .nil)) = _
      rw [Erlang.lists.«sort/1»]; rfl
    · show Erlang.lists.«sort/1» (.cons (.atom "rounded") .nil) = _
      rw [Erlang.lists.«sort/1»]; rfl
  · show Erlang.lists.«sort/1» .nil = _
    rw [Erlang.lists.«sort/1»]; rfl

/-- The flags of an operand `c` with the sticky bit for the digits `t` below it
are the flags of the digits together. -/
theorem flagsC_tail (c k t : Nat) (c1 : 1 ≤ c) (ht : t < 10 ^ k)
    (hbig : (k ≠ 0 ∨ t ≠ 0) → 34 < ndig c) :
    flagsC c (decide (t ≠ 0)) = flagsC (c * 10 ^ k + t) false := by
  unfold flagsC
  have nX := ndig_tailA c k t c1 ht
  rw [nX]
  by_cases big : 34 < ndig c
  · have big2 : 34 < ndig c + k := by omega
    rw [ite_t big, ite_t big2]
    congr 1
    obtain ⟨d, hd⟩ : ∃ d, ndig c - 34 = d := ⟨_, rfl⟩
    have hd2 : ndig c + k - 34 = d + k := by omega
    rw [hd, hd2]
    have pk := pow10_posA k
    have pd := pow10_posA d
    have hmod : (c * 10 ^ k + t) % 10 ^ (d + k) = (c % 10 ^ d) * 10 ^ k + t := by
      have q : (c * 10 ^ k + t) / 10 ^ k = c := by
        rw [Nat.mul_comm, Nat.mul_add_div pk, Nat.div_eq_of_lt ht, Nat.add_zero]
      rw [Nat.pow_add, Nat.mul_comm (10 ^ d), Nat.mod_mul, q]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      rw [Nat.add_comm, Nat.mul_comm]
    rw [hmod]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.false_or]
    constructor
    · rintro (h | h)
      · omega
      · intro h0
        have : (c % 10 ^ d) * 10 ^ k = 0 := by omega
        rcases Nat.mul_eq_zero.mp this with h1 | h1 <;> omega
    · intro h
      by_cases t0 : t = 0
      · right; intro h0; apply h; rw [h0, t0]; simp
      · left; exact t0
  · have k0 : k = 0 := Classical.byContradiction fun hk => big (hbig (Or.inl hk))
    have t0 : t = 0 := Classical.byContradiction fun hk => big (hbig (Or.inr hk))
    subst k0 t0
    simp [big]

end DecimalLaws
