module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.AlgebraLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Add
public import DecimalLaws.MultCode
public import DecimalLaws.Finite
public import DecimalLaws.Representable

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
Laws that relate `Decimal.add/2` and `Decimal.mult/2`. When every intermediate
result is representable, each call returns its exact result (`add_exact_writes`,
`mult_exact_writes`) from any good process dictionary, so the laws reduce to
the arithmetic of the coefficients.
-/

namespace DecimalLaws

open Elixir.Decimal.AlgebraLawsTest Elixir.DecimalLaws

theorem sum_tuple (s1 c1 s2 c2 e : Int) (h : s1 * c1 + s2 * c2 ≠ 0) :
    «sum/2» (.tuple #[.integer s1, .integer c1, .integer e]) (.tuple #[.integer s2, .integer c2, .integer e]) =
      .ok (.tuple #[.integer (sgn (s1 * c1 + s2 * c2)), .integer (s1 * c1 + s2 * c2).natAbs, .integer e]) := by
  simp only [«sum/2», Lynx.Except.guard_ok, Erlang.erlang.«=:=/2_self», Term.true,
    Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind]
  generalize s1 * c1 + s2 * c2 = v at h ⊢
  split
  · rename_i heq; simp at heq; omega
  · simp only [Lynx.Except.guard_ok, cmp_lt, sgn]
    by_cases n : v < 0
    · simp [n, Erlang.erlang.«-/1_integer»]; omega
    · simp [n]; omega

theorem sum_zero (s1 c1 s2 c2 e : Int) (h : s1 * c1 + s2 * c2 = 0) :
    «sum/2» (.tuple #[.integer s1, .integer c1, .integer e]) (.tuple #[.integer s2, .integer c2, .integer e]) =
      .ok (.atom "zero") := by
  simp only [«sum/2», Lynx.Except.guard_ok, Erlang.erlang.«=:=/2_self», Term.true,
    Erlang.erlang.«*/2_integers», Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind, h]
  rfl

theorem product_tuple (s1 c1 e1 s2 c2 e2 : Int) :
    «product/2» (.tuple #[.integer s1, .integer c1, .integer e1])
      (.tuple #[.integer s2, .integer c2, .integer e2]) =
        .ok (.tuple #[.integer (s1 * s2), .integer (c1 * c2), .integer (e1 + e2)]) := rfl

theorem sgn_scale (s : Int) (c : Nat) (v : Int) (hs : s = 1 ∨ s = -1) (hc : c ≠ 0) (hv : v ≠ 0) :
    sgn (s * c * v) = s * sgn v := by
  have hc' : (0 : Int) < c := by omega
  have key : (v < 0 → (c : Int) * v < 0) ∧ (¬ v < 0 → 0 < (c : Int) * v) :=
    ⟨fun n => Int.mul_neg_of_pos_of_neg hc' n, fun n => Int.mul_pos hc' (by omega)⟩
  rw [Int.mul_assoc]
  unfold sgn
  generalize (c : Int) * v = w at key ⊢
  rcases hs with rfl | rfl <;> split <;> split <;> omega

theorem natAbs_scale (s : Int) (c : Nat) (v : Int) (hs : s = 1 ∨ s = -1) :
    (s * c * v).natAbs = c * v.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rcases hs with rfl | rfl <;> simp

theorem distributive (x y z : Term) (requires : «distributive:requires/3» x y z = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «distributive:ensures/3» Erlang.program.fun_table depth x y z) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«distributive:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fx, fy⟩, fz⟩, nx⟩, -⟩, -⟩, hyz⟩, zs⟩, rs⟩, rxy⟩, rxz⟩, rxs⟩ := requires
  obtain ⟨s1, c1, e1, hs1, rfl⟩ := finite_spec fx
  obtain ⟨s2, c2, e, hs2, rfl⟩ := finite_spec fy
  obtain ⟨s3, c3, e3, hs3, rfl⟩ := finite_spec fz
  simp only [Erlang.erlang.«element/2»] at nx
  have c1z : c1 ≠ 0 := by intro h; subst h; simp at nx
  simp [Erlang.erlang.«element/2»] at hyz
  subst hyz
  have hv : s2 * (c2 : Int) + s3 * c3 ≠ 0 := by
    intro h0
    rw [sum_zero _ _ _ _ _ h0] at zs
    simp [ne_atoms, boolT] at zs
  rw [sum_tuple _ _ _ _ _ hv, Lynx.Except.ok_bind] at rs rxs
  rw [product_tuple, Lynx.Except.ok_bind, ← Int.natCast_mul] at rxs rxy rxz
  have bs := representable_nat rs
  have bxs := representable_nat rxs
  have bxy := representable_nat rxy
  have bxz := representable_nat rxz
  have hW : s1 * s2 * ((c1 * c2 : Nat) : Int) + s1 * s3 * ((c1 * c3 : Nat) : Int) =
      s1 * c1 * (s2 * c2 + s3 * c3) := by
    simp only [Int.natCast_mul]
    grind
  have hsgn := sgn_scale s1 c1 _ hs1 c1z hv
  have habs := natAbs_scale s1 c1 (s2 * c2 + s3 * c3) hs1
  rw [← hW] at hsgn habs
  have hW0 : s1 * s2 * ((c1 * c2 : Nat) : Int) + s1 * s3 * ((c1 * c3 : Nat) : Int) ≠ 0 := by
    intro h0
    rw [h0] at habs
    have := Nat.mul_ne_zero c1z (Int.natAbs_ne_zero.mpr hv)
    simp at habs
    omega
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have hD := ofTable_inner Erlang.program.fun_table n
  have A := add_exact_writes _ _ hD s2 c2 s3 c3 e hs2 hs3 hv bs.1 bs.2.1 bs.2.2
  have M := mult_exact_writes n s1 c1 e1 (sgn (s2 * c2 + s3 * c3)) (s2 * (c2 : Int) + s3 * c3).natAbs e hs1
    (sgn_cases _) bxs.1 bxs.2.1 bxs.2.2
  have P := mult_exact_writes n s1 c1 e1 s2 c2 e hs1 hs2 bxy.1 bxy.2.1 bxy.2.2
  have Q := mult_exact_writes n s1 c1 e1 s3 c3 e hs1 hs3 bxz.1 bxz.2.1 bxz.2.2
  have S := add_exact_writes _ _ hD (s1 * s2) (c1 * c2) (s1 * s3) (c1 * c3) (e1 + e)
    (mult_sign_cases _ _ hs1 hs2) (mult_sign_cases _ _ hs1 hs3) hW0 (by rw [habs]; exact bxs.1) bxs.2.1 bxs.2.2
  apply seq_writes
  simp only [Lynx.apply_eq, «distributive:ensures/3», decimal_tuple, ofExcept_ok_bind]
  apply writes_bind A
  apply writes_bind M
  apply writes_bind P
  apply writes_bind Q
  apply writes_bind S
  rw [hsgn, habs]
  simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

end DecimalLaws
