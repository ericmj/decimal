module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.SqrtLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Common
public import DecimalLaws.Finite
public import DecimalLaws.Representable
public import DecimalLaws.SqrtWith
public import DecimalLaws.SqrtCheck
public import DecimalLaws.SqrtMath
public import DecimalLaws.SqrtRun

@[expose] public section

open Lynx

namespace DecimalLaws

open Elixir.Decimal.SqrtLawsTest

set_option linter.unusedSimpArgs false

/-!
The laws of `Decimal.sqrt/1` on positive representable decimals: it returns
`sqrtQE` (`sqrt_writes`), which `correctly_rooted?/2` accepts (`cr_true`),
the root of an exact square is its root at half the exponent (`sqrtQE_square`),
and the flags it leaves are none for an exact root and `:inexact` and
`:rounded` otherwise (`sqrt_records`, `ef_true`).
-/

theorem sqrt_req {x : Term}
    (h : Lynx.Except.andAlso
      (Lynx.Except.andAlso (Elixir.DecimalLaws.«representable?/1» x)
        (do
          let _1 ← Erlang.erlang.«element/2» (Term.integer 1) x
          Erlang.erlang.«==/2» _1 (Term.integer 1))
        true)
      (do
        let _4 ← Erlang.erlang.«element/2» (Term.integer 2) x
        Erlang.erlang.«/=/2» _4 (Term.integer 0))
      true = .ok Term.true) :
    ∃ c : Nat, ∃ e : Int, 1 ≤ c ∧ c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111 ∧
      x = .tuple #[.integer 1, .integer c, .integer e] := by
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨rx, h1⟩, h2⟩ := h
  obtain ⟨s, c, e, -, hc, lo, hi, rfl⟩ := representable_spec rx
  simp only [Erlang.erlang.«element/2»] at h1 h2
  have s1 : s = 1 := by
    by_cases h : s = 1
    · exact h
    · simp [h] at h1
  have c0 : c ≠ 0 := by intro h; subst h; simp at h2
  subst s1
  exact ⟨c, e, by omega, hc, lo, hi, rfl⟩

theorem sqrt_rounded (x : Term) (requires : «sqrt_rounded:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_rounded:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨c, e, c0, hc, lo, hi, rfl⟩ := sqrt_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have w := sqrt_writes _ _ (ofTable_inner Erlang.program.fun_table n) c e c0 hc lo hi
  apply seq_writes
  simp only [Lynx.apply_eq, «sqrt_rounded:ensures/1», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind w
  rw [cr_true _ _ _ _ (sqrtQE_good c e c0 hc).1]
  exact writes_ok _

theorem sqrt_square_req {r f : Term} (h : «sqrt_square:requires/2» r f = .ok Term.true) :
    ∃ ri : Nat, ∃ fi : Int, 1 ≤ ri ∧ ri * ri < 10 ^ 34 ∧ -6176 ≤ 2 * fi ∧ 2 * fi ≤ 6111 ∧
      r = .integer ri ∧ f = .integer fi := by
  simp only [«sqrt_square:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨hr, hpos⟩, h3⟩ := h
  obtain ⟨ri, rfl⟩ := is_integer_spec hr
  simp only [Erlang.erlang.«>/2_integers»] at hpos
  have r0 : 0 < ri := of_ite_true hpos
  simp only [Erlang.erlang.«*/2_integers», Lynx.Except.ok_bind] at h3
  cases hf : Erlang.erlang.«*/2» (.integer 2) f with
  | error ex => rw [hf] at h3; cases h3
  | ok v =>
    rw [hf, Lynx.Except.ok_bind] at h3
    obtain ⟨s, c, e, -, hc, lo, hi, heq⟩ := representable_spec h3
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at heq
    obtain ⟨-, hcr, rfl⟩ := heq
    rcases Erlang.erlang.«*/2_ok_cases» hf with ⟨x, y, hx, rfl, hv⟩ | ⟨fl, hv⟩
    · simp only [Term.integer.injEq] at hx hv
      subst hx
      obtain ⟨rn, rfl⟩ : ∃ rn : Nat, ri = rn := ⟨ri.toNat, by omega⟩
      have hcr' : c = rn * rn := by exact_mod_cast hcr.symm
      refine ⟨rn, y, by omega, by rw [← hcr']; exact hc, by omega, by omega, rfl, rfl⟩
    · cases hv

theorem sqrt_square (r : Term) (f : Term) (requires : «sqrt_square:requires/2» r f = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_square:ensures/2» Erlang.program.fun_table depth r f) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨r, f, r0, hr, lo, hi, rfl, rfl⟩ := sqrt_square_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  have w := sqrt_writes _ _ (ofTable_inner Erlang.program.fun_table n) (r * r) (2 * f)
    (Nat.mul_pos r0 r0) hr lo hi
  rw [sqrtQE_square] at w
  apply seq_writes
  simp only [Lynx.apply_eq, «sqrt_square:ensures/2», Erlang.erlang.«*/2_integers», Result.ofExcept_ok,
    rok_bind, decimal_tuple, ofExcept_ok_bind, bind_assoc]
  rw [show (r : Int) * r = ((r * r : Nat) : Int) by push_cast; rfl]
  apply writes_bind w
  rw [eq_self_true]
  exact writes_ok _

theorem sqrt_flags (x : Term) (requires : «sqrt_flags:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «sqrt_flags:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨c, e, c0, hc, lo, hi, rfl⟩ := sqrt_req requires
  obtain ⟨-, a, b, j, N, hx, hE, hiff⟩ := sqrtQE_good c e c0 hc
  have hk := ef_true (sqrtQE c e).1 (sqrtQE c e).2 c e a b j N hx hE
  have F : (if (sqrtQE c e).1 * (sqrtQE c e).1 * 100 ^ j = N then Term.nil else atoms ["inexact", "rounded"]) =
      (if (sqrtPre c e).2.2 then atoms ["inexact", "rounded"] else .nil) := by
    cases hb : (sqrtPre c e).2.2
    · simp [hiff.mpr hb]
    · have : ¬ ((sqrtQE c e).1 * (sqrtQE c e).1 * 100 ^ j = N) := by rw [hiff, hb]; decide
      simp [this]
  rw [F] at hk
  have hs : Erlang.lists.«sort/1» (if (sqrtPre c e).2.2 then atoms ["inexact", "rounded"] else .nil) =
      .ok (if (sqrtPre c e).2.2 then atoms ["inexact", "rounded"] else .nil) := by
    split
    · exact sort_inexact_rounded
    · exact sort_nil
  refine sqrt_flags_ensures _ (dec 1 c e) _ _ _ 1 (decimal_tuple _ _ _) ?_ hs hk
  intro m hm env henv
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact sqrt_records _ _ (ofTable_inner Erlang.program.fun_table k) c e c0 hc lo hi env henv

end DecimalLaws
