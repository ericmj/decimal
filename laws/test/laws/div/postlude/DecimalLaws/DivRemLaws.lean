module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.DivLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Common
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.Pow10
public import DecimalLaws.DivRem
public import DecimalLaws.DivLaws

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The law of `Decimal.div_rem/2`: from the fresh process dictionary `div_rem/2`
returns `divRemT` (`div_rem_writes`), whose quotient and remainder satisfy
`divided_with_remainder?/3` (`dwr_true`).
-/

namespace DecimalLaws

open Elixir.Decimal.DivLawsTest

theorem andAlso_bool' (a b bb : Bool) :
    Lynx.Except.andAlso (.ok (boolT a)) (.ok (boolT b)) bb = .ok (boolT (a && b)) := by
  cases a <;> cases b <;> rfl

theorem andAlso_true' (x : Except Exception Term) (bb : Bool) :
    Lynx.Except.andAlso (.ok Term.true) x bb = x := rfl

theorem dec_keys_c1 (s c e : Int) : Term.getMapKeys [.atom "coef"] (dec s c e) = [.integer c] := id rfl

theorem dec_keys_s1 (s c e : Int) : Term.getMapKeys [.atom "sign"] (dec s c e) = [.integer s] := id rfl

theorem orElse_true (x : Except Exception Term) (bb : Bool) :
    Lynx.Except.orElse (.ok Term.true) x bb = .ok Term.true := rfl

theorem integral_spec (s : Int) (c : Nat) (e : Int) (h : c = 0 ∨ 0 ≤ e) :
    «integral?/1» (dec s c e) = .ok Term.true := by
  simp only [«integral?/1», dec_keys3, cmp_eq, cmp_ge, orElse_bool]
  have : (decide ((c : Int) = 0) || decide (0 ≤ e)) = true := by
    rcases h with h | h <;> simp [h]
  rw [this, boolT_true]
  exact orElse_true _ _

theorem dwr_true (sq : Int) (Qv : Nat) (Qe tr : Int) (Rv : Nat) (Re s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat)
    (e2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hsq : sq = divSign s1 s2) (htr : tr = s1)
    (hint : Qv = 0 ∨ 0 ≤ Qe)
    (eq : ∀ b : Int, b ≤ e1 → b ≤ e2 → b ≤ Qe → b ≤ Re → b ≤ 0 →
      Qv * B * 10 ^ (Qe - b).toNat * 10 ^ (e2 - b).toNat + Rv * 10 ^ (Re - b).toNat * 10 ^ (-b).toNat =
        A * 10 ^ (e1 - b).toNat * 10 ^ (-b).toNat)
    (lt : ∀ b : Int, b ≤ e2 → b ≤ Re → Rv * 10 ^ (Re - b).toNat < B * 10 ^ (e2 - b).toNat) :
    «divided_with_remainder?/3» (.tuple #[dec sq Qv Qe, dec tr Rv Re]) (dec s1 A e1) (dec s2 B e2) =
      .ok Term.true := by
  simp only [«divided_with_remainder?/3», dec_keys_exp, Lynx.Except.ok_bind, min_int, Lynx.Except.pure_eq_ok,
    integral_spec sq Qv Qe hint]
  generalize hb : min (min (min (min e1 e2) Qe) Re) 0 = b
  have b1 : b ≤ e1 := by omega
  have b2 : b ≤ e2 := by omega
  have b3 : b ≤ Qe := by omega
  have b4 : b ≤ Re := by omega
  have b5 : b ≤ 0 := by omega
  have E := eq b b1 b2 b3 b4 b5
  have L := lt b b2 b4
  rw [signed_spec _ _ _ _ b1, signed_spec _ _ _ _ b2, signed_spec _ _ _ _ b3, signed_spec _ _ _ _ b4]
  obtain ⟨n, hn⟩ : ∃ n : Nat, -b = n := ⟨(-b).toNat, by omega⟩
  generalize (e1 - b).toNat = u at *
  generalize (e2 - b).toNat = v at *
  generalize (Qe - b).toNat = w at *
  generalize (Re - b).toNat = z at *
  have hn' : (-b).toNat = n := by omega
  rw [hn'] at E
  simp only [Erlang.erlang.«-/1_integer», hn, test_pow10, Lynx.Except.ok_bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«abs/1», cmp_eq, cmp_lt, andAlso_bool', dec_keys_coef,
    dec_keys_sign, dec_keys3, andAlso_true', dec_keys_c1, dec_keys_s1, Lynx.Except.pure_eq_ok]
  have D1 : sq * (Qv : Int) * 10 ^ w * (s2 * (B : Int) * 10 ^ v) + tr * (Rv : Int) * 10 ^ z * 10 ^ n =
      s1 * (A : Int) * 10 ^ u * 10 ^ n := by
    have E' := congrArg (fun x : Nat => (x : Int)) E
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at E'
    subst hsq htr
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp only [divSign] <;> simp <;> grind
  have D2 : ((tr * (Rv : Int) * 10 ^ z).natAbs : Int) < ((s2 * (B : Int) * 10 ^ v).natAbs : Int) := by
    subst htr
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp [Int.natAbs_mul, Int.natAbs_pow] <;>
      exact_mod_cast L
  rw [decide_eq_true D1, decide_eq_true D2, decide_eq_true htr]
  rw [orElse_bool, Bool.or_true, Bool.and_self, boolT_true]
  rfl

theorem dwr_divRemT (s1 : Int) (A : Nat) (e1 s2 : Int) (B : Nat) (e2 : Int) (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) (hB0 : 0 < B) :
    «divided_with_remainder?/3» (divRemT s1 A e1 s2 B e2) (dec s1 A e1) (dec s2 B e2) = .ok Term.true := by
  rw [divRemT, remQ]
  have hp : e1 - min e1 e2 = ((e1 - min e1 e2).toNat : Int) := by omega
  have hq : e2 - min e1 e2 = ((e2 - min e1 e2).toNat : Int) := by omega
  generalize (e1 - min e1 e2).toNat = p at *
  generalize (e2 - min e1 e2).toNat = q at *
  have Dp : 0 < B * 10 ^ q := Nat.mul_pos hB0 (pow_pos10 _)
  -- every base `b` of the check is the smaller exponent lowered by `k`
  have shift : ∀ b : Int, b ≤ e1 → b ≤ e2 → ∃ k : Nat, (e1 - b).toNat = p + k ∧ (e2 - b).toNat = q + k ∧
      (min e1 e2 - b).toNat = k := fun b h1 h2 => ⟨(min e1 e2 - b).toNat, by omega, by omega, rfl⟩
  split
  · rename_i z
    have lt0 : A * 10 ^ p < B * 10 ^ q := (Nat.div_eq_zero_iff_lt Dp).mp z
    rw [z, Nat.mul_zero, Nat.sub_zero]
    apply dwr_true _ 0 _ _ (A * 10 ^ p) (min e1 e2) s1 A e1 s2 B e2 hs1 hs2 rfl rfl (Or.inl rfl)
    · intro b h1 h2 _ _ _
      obtain ⟨k, hk1, -, hk3⟩ := shift b h1 h2
      rw [hk1, hk3, Nat.pow_add, ← Nat.mul_assoc]
      simp
    · intro b h2 h4
      obtain ⟨k, -, hk2, hk3⟩ := shift b (by omega) h2
      rw [hk2, hk3, Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right lt0 (pow_pos10 _)
  · rename_i z
    have hdm := Nat.div_add_mod (A * 10 ^ p) (B * 10 ^ q)
    have hml := Nat.mod_lt (A * 10 ^ p) Dp
    have hR : A * 10 ^ p - B * 10 ^ q * (A * 10 ^ p / (B * 10 ^ q)) = A * 10 ^ p % (B * 10 ^ q) := by omega
    rw [hR]
    apply dwr_true _ _ 0 _ _ (min e1 e2) s1 A e1 s2 B e2 hs1 hs2 rfl rfl (Or.inr (by omega))
    · intro b h1 h2 _ h4 h5
      obtain ⟨k, hk1, hk2, hk3⟩ := shift b h1 h2
      rw [hk1, hk2, hk3, show (0 - b).toNat = (-b).toNat by omega]
      generalize A * 10 ^ p / (B * 10 ^ q) = Qf at *
      generalize A * 10 ^ p % (B * 10 ^ q) = R at *
      rw [Nat.pow_add, Nat.pow_add]
      have := congrArg (· * 10 ^ k * 10 ^ (-b).toNat) hdm
      grind
    · intro b h2 h4
      obtain ⟨k, -, hk2, hk3⟩ := shift b (by omega) h2
      rw [hk2, hk3, Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hml (pow_pos10 _)

theorem div_rem_req {x y : Term} (h : «div_rem_identity:requires/2» x y = .ok Term.true) :
    ∃ s1 : Int, ∃ A : Nat, ∃ e1 s2 : Int, ∃ B : Nat, ∃ e2 : Int, (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧
      A < 10 ^ 34 ∧ 0 < B ∧ B < 10 ^ 34 ∧ -6176 ≤ e1 ∧ e1 ≤ 6111 ∧ -6176 ≤ e2 ∧ e2 ≤ 6111 ∧
      A * 10 ^ (e1 - min e1 e2).toNat < B * 10 ^ (e2 - min e1 e2).toNat * 10 ^ 34 ∧
      x = .tuple #[.integer s1, .integer A, .integer e1] ∧ y = .tuple #[.integer s2, .integer B, .integer e2] := by
  simp only [«div_rem_identity:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨⟨rx, ry⟩, hb⟩, hf⟩ := h
  obtain ⟨s1, A, e1, hs1, hA, l1, u1, rfl⟩ := representable_spec rx
  obtain ⟨s2, B, e2, hs2, hB, l2, u2, rfl⟩ := representable_spec ry
  simp only [Erlang.erlang.«element/2»] at hb
  have b0 : B ≠ 0 := by intro h; subst h; simp at hb
  simp only [decimal_tuple, Lynx.Except.ok_bind, «quotient_fits?/2», dec_keys_exp, Lynx.Except.pure_eq_ok,
    min_int, signed_spec _ _ _ _ (Int.min_le_left e1 e2), signed_spec _ _ _ _ (Int.min_le_right e1 e2),
    Erlang.erlang.«abs/1», Erlang.erlang.«*/2_integers», cmp_lt] at hf
  have hf' : (((s1 * (A : Int) * 10 ^ (e1 - min e1 e2).toNat).natAbs : Nat) : Int) <
      (((s2 * (B : Int) * 10 ^ (e2 - min e1 e2).toNat).natAbs : Nat) : Int) *
        10000000000000000000000000000000000 := by
    by_cases c : (((s1 * (A : Int) * 10 ^ (e1 - min e1 e2).toNat).natAbs : Nat) : Int) <
        (((s2 * (B : Int) * 10 ^ (e2 - min e1 e2).toNat).natAbs : Nat) : Int) *
          10000000000000000000000000000000000
    · exact c
    · rw [decide_eq_false c] at hf; simp [boolT] at hf
  refine ⟨s1, A, e1, s2, B, e2, hs1, hs2, hA, by omega, hB, l1, u1, l2, u2, ?_, rfl, rfl⟩
  have a1 : (s1 * (A : Int) * 10 ^ (e1 - min e1 e2).toNat).natAbs = A * 10 ^ (e1 - min e1 e2).toNat := by
    rcases hs1 with rfl | rfl <;> simp [Int.natAbs_mul, Int.natAbs_pow]
  have a2 : (s2 * (B : Int) * 10 ^ (e2 - min e1 e2).toNat).natAbs = B * 10 ^ (e2 - min e1 e2).toNat := by
    rcases hs2 with rfl | rfl <;> simp [Int.natAbs_mul, Int.natAbs_pow]
  rw [a1, a2] at hf'
  generalize A * 10 ^ (e1 - min e1 e2).toNat = N at *
  generalize B * 10 ^ (e2 - min e1 e2).toNat = D at *
  rw [show (10 : Nat) ^ 34 = 10000000000000000000000000000000000 by decide]
  omega

theorem div_rem_identity (x y : Term) (requires : «div_rem_identity:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_rem_identity:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨s1, A, e1, s2, B, e2, hs1, hs2, hA, hB0, hB, l1, u1, l2, u2, fits, rfl, rfl⟩ := div_rem_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  have w := div_rem_writes _ _ hD s1 A e1 s2 B e2 hA hB0 hB l1 u1 l2 u2 fits
  apply seq_writes
  simp only [Lynx.apply_eq, «div_rem_identity:ensures/2», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind w
  rw [dwr_divRemT s1 A e1 s2 B e2 hs1 hs2 hB0]
  exact writes_ok _

end DecimalLaws
