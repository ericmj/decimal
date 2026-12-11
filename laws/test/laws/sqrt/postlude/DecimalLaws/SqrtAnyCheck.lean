module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SqrtLawsTest
public import Elixir.DecimalLaws
public import DecimalLaws.Common
public import DecimalLaws.Pure
public import DecimalLaws.Ctx
public import DecimalLaws.Pow10

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`rounded_root?/3` on a root `q * 10 ^ E` of `c * 10 ^ e` at precision `P`:
given the operand as `M`, scaled by `100 ^ j` against the square of the root
(as `RootGood` has it), the check holds once `q` has at most `P` digits and
squares to `M` at that scale, or has `P` digits and the doubled root, scaled
by 20, is between its bounds (`RootOK`, `rr_true`).
-/

namespace DecimalLaws

open Elixir.Decimal.SqrtLawsTest

/-- The lower bound of `rounded_root?/3` on twenty times the root. -/
def rrLow (P q : Nat) : Nat := if q = 10 ^ (P - 1) then 20 * q - 1 else 20 * q - 10

/-- What `rounded_root?/3` checks of `q`, with `H` the square of the unit of
`q` and `V` four hundred times the operand, at one scale. -/
def RootChk (P q H V : Nat) : Prop :=
  q < 10 ^ P ∧ (400 * q * q * H = V ∨ (10 ^ (P - 1) ≤ q ∧
    (rrLow P q * rrLow P q * H < V ∨ (rrLow P q * rrLow P q * H = V ∧ (q = 10 ^ (P - 1) ∨ q % 2 = 0))) ∧
    (V < (20 * q + 10) * (20 * q + 10) * H ∨ (V = (20 * q + 10) * (20 * q + 10) * H ∧ q % 2 = 0))))

/-- The check of the root `q * 10 ^ j` of `M`. -/
abbrev RootOK (P q j M : Nat) : Prop := RootChk P q (100 ^ j) (400 * M)

theorem rr_scale (P q H V k : Nat) (hk : 0 < k) : RootChk P q H V ↔ RootChk P q (H * k) (V * k) := by
  unfold RootChk
  have l : ∀ A : Nat, A * (H * k) < V * k ↔ A * H < V := fun A => by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right hk
  have l2 : ∀ A : Nat, V * k < A * (H * k) ↔ V < A * H := fun A => by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right hk
  have q2 : ∀ A : Nat, A * (H * k) = V * k ↔ A * H = V := fun A => by
    rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff hk
  have q3 : ∀ A : Nat, V * k = A * (H * k) ↔ V = A * H := fun A => by
    rw [← Nat.mul_assoc]; exact Nat.mul_right_cancel_iff hk
  simp only [l, l2, q2, q3]

theorem rr_true (P q : Nat) (E : Int) (c : Nat) (e : Int) (a b j M : Nat) (hP : 1 ≤ P) (q1 : 1 ≤ q)
    (hx : c * 10 ^ a = M * 10 ^ b) (hE : e + b = 2 * (E - j) + a) (ok : RootOK P q j M) :
    «rounded_root?/3» (dec 1 q E) (.tuple #[.integer 1, .integer c, .integer e]) (.integer P) = .ok Term.true := by
  obtain ⟨u, hu⟩ : ∃ u : Nat, e - min e (2 * E) = u := ⟨(e - min e (2 * E)).toNat, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : Nat, 2 * E - min e (2 * E) = w := ⟨(2 * E - min e (2 * E)).toNat, by omega⟩
  have K : c * 10 ^ u * 100 ^ j = M * 10 ^ w := by
    have hp : u + 2 * j + b = w + a := by omega
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < 10) (n := a))
    have h100 : (100 : Nat) ^ j = 10 ^ (2 * j) := by rw [Nat.pow_mul]
    rw [h100]
    calc c * 10 ^ u * 10 ^ (2 * j) * 10 ^ a = c * 10 ^ a * (10 ^ u * 10 ^ (2 * j)) := by grind
      _ = M * 10 ^ b * 10 ^ (u + 2 * j) := by rw [hx, Nat.pow_add]
      _ = M * 10 ^ (w + a) := by rw [Nat.mul_assoc, ← Nat.pow_add, show b + (u + 2 * j) = w + a by omega]
      _ = M * 10 ^ w * 10 ^ a := by rw [Nat.pow_add, Nat.mul_assoc]
  have chk : RootChk P q (10 ^ w) (400 * c * 10 ^ u) := by
    have s1 := (rr_scale P q (100 ^ j) (400 * M) (10 ^ w) (Nat.pow_pos (by omega))).mp ok
    have s2 := (rr_scale P q (10 ^ w) (400 * c * 10 ^ u) (100 ^ j) (Nat.pow_pos (by omega))).mpr
    apply s2
    rw [show 10 ^ w * 100 ^ j = 100 ^ j * 10 ^ w by grind, show 400 * c * 10 ^ u * 100 ^ j = 400 * M * 10 ^ w by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc c, K]; grind]
    exact s1
  have q0 : ¬ ((q : Int) ≤ 0) := by omega
  simp only [«rounded_root?/3», dec_keys4, Erlang.erlang.«is_integer/1», cmp_gt, Term.true,
    Lynx.Except.andAlso_true, show (0 : Int) < q by omega, decide_true, boolT_true, guard_true,
    Erlang.erlang.«*/2_integers», min_int, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», hu, hw,
    test_pow10, show (P : Int) - 1 = ((P - 1 : Nat) : Int) by omega, cmp_eq]
  have e1 : (10 : Int) ^ (P - 1) = ((10 ^ (P - 1) : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have e2 : (10 : Int) ^ P = ((10 ^ P : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have e3 : (10 : Int) ^ w = ((10 ^ w : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have e4 : 400 * (c : Int) * 10 ^ u = ((400 * c * 10 ^ u : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]; rfl
  have e5 : 20 * (q : Int) + 10 = ((20 * q + 10 : Nat) : Int) := by push_cast; rfl
  have e6 : 400 * (q : Int) * q * 10 ^ w = ((400 * q * q * 10 ^ w : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]; rfl
  have r2 : Erlang.erlang.«rem/2» (.integer q) (.integer 2) = .ok (.integer ((q % 2 : Nat) : Int)) :=
    rem_nat q 2 (by omega)
  unfold RootChk rrLow at chk
  rw [e4, e6, e1, e2, e3]
  generalize 10 ^ (P - 1) = T at chk ⊢
  generalize 10 ^ P = U at chk ⊢
  generalize 10 ^ w = S at chk ⊢
  generalize 400 * c * 10 ^ u = V at chk ⊢
  simp only [Erlang.erlang.«+/2_integers», e5, Lynx.Except.ok_bind, cmp_lt, cmp_ge, cmp_eq, r2]
  have key : ∀ X : Bool, X = true → (Except.ok (boolT X) : Except Exception Term) = .ok (.atom "true") := by
    intro X h; rw [h]; rfl
  split
  · rename_i heq
    have hl : ¬ q = T := by
      intro h; subst h; simp [boolT] at heq
    rw [ite_f hl] at chk
    have eL : 20 * (q : Int) - 10 = ((20 * q - 10 : Nat) : Int) := by omega
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», eL, cmp_lt, cmp_eq, andAlso_bool, orElse_bool]
    apply key
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
    exact_mod_cast chk
  · rename_i heq
    have hl : q = T := by
      apply Classical.byContradiction; intro h
      have : ¬ (q : Int) = T := by omega
      simp [this, boolT] at heq
    rw [ite_t hl] at chk
    have eL : 20 * (q : Int) - 1 = ((20 * q - 1 : Nat) : Int) := by omega
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers», eL, cmp_lt, cmp_eq, andAlso_bool, orElse_bool]
    apply key
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
    exact_mod_cast chk
  · rename_i h1 h2
    cases hd : decide ((q : Int) = T) <;> simp [hd, boolT] at h1 h2

end DecimalLaws
