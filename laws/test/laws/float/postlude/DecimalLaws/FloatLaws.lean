module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.FloatLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Common
public import DecimalLaws.Finite
public import DecimalLaws.Pow10
public import DecimalLaws.FloatBase
public import DecimalLaws.FloatCheck
public import DecimalLaws.FloatNearest
public import DecimalLaws.FloatFast
public import DecimalLaws.FloatGeneral

@[expose] public section

open Lynx

/-!
The law `to_float_nearest`: the requires give a nonzero decimal whose magnitude
lies between DBL_MIN and DBL_MAX (`lw_req`), `to_float/1` returns a float that
`Mid` accepts by its fast path (`fast_code`) or its general one
(`general_code`), and `nearest?/2` accepts that float (`nearest_code`).
-/

namespace DecimalLaws

theorem lw_min (a b : Int) : Erlang.erlang.«min/2» (.integer a) (.integer b) = .ok (.integer (min a b)) := by
  simp only [Erlang.erlang.«min/2», Term.compare_integers, Except.ok.injEq]
  split <;> rename_i h <;> rw [Ordering.isLE_iff_ne_gt, Int.compare_eq_gt] at h <;> congr 1 <;> omega

theorem lw_pow10 (k : Nat) : (10 : Int) ^ k = ((10 ^ k : Nat) : Int) := by simp

/-- `value_compare/2` of a positive `dec` against a positive decimal literal with its
keys in the order `within_double?/1` writes them. -/
theorem lw_value_compare (c1 : Nat) (e1 : Int) (c2 : Int) (e2 : Int) :
    Elixir.DecimalLaws.«value_compare/2» (dec 1 c1 e1)
        (.map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "coef", .integer c2),
          (.atom "exp", .integer e2), (.atom "sign", .integer 1)]) =
      .ok (ordAtom (icmp (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int))
        (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)))) := by
  rw [Elixir.DecimalLaws.«value_compare/2»]
  ck_maps
  simp only [lw_min, mul_int, sub_int, Lynx.Except.ok_bind]
  rw [show e1 - min e1 e2 = ((e1 - e2).toNat : Int) by omega,
    show e2 - min e1 e2 = ((e2 - e1).toNat : Int) by omega]
  simp only [test_pow10, lw_pow10, Lynx.Except.ok_bind, mul_int, Elixir.DecimalLaws.«integer_compare/2»,
    lt_int, gt_int, guard_tb, Lynx.Except.pure_eq_ok, icmp]
  (repeat' split) <;> simp only [ordAtom, Except.ok.injEq, Term.atom.injEq, String.reduceEq, Int.one_mul] at * <;>
    omega

theorem lw_ne_atom (o : Ordering) (a : String) (h : Erlang.erlang.«/=/2» (ordAtom o) (.atom a) = .ok Term.true) :
    ordAtom o ≠ .atom a := by
  intro eq
  rw [eq] at h
  simp [Erlang.erlang.«/=/2», Term.true, Term.false] at h

theorem lw_icmp_ne_lt (a b : Int) (h : ordAtom (icmp a b) ≠ .atom "lt") : b ≤ a := by
  simp only [icmp] at h
  (repeat' split at h) <;> simp_all [ordAtom] <;> omega

theorem lw_icmp_ne_gt (a b : Int) (h : ordAtom (icmp a b) ≠ .atom "gt") : a ≤ b := by
  simp only [icmp] at h
  (repeat' split at h) <;> simp_all [ordAtom] <;> omega

open Elixir.Decimal.FloatLawsTest in
/-- The requires of `to_float_nearest`: a nonzero decimal between DBL_MIN and
DBL_MAX in magnitude, in the forms `check_code` takes. -/
theorem lw_req {x : Term} (h : «to_float_nearest:requires/1» x = .ok Term.true) :
    ∃ s : Int, ∃ c : Nat, ∃ e : Int, (s = 1 ∨ s = -1) ∧ 1 ≤ c ∧
      22250738585072014 * 10 ^ (-324 - e).toNat ≤ c * 10 ^ (e + 324).toNat ∧
      c * 10 ^ (e - 292).toNat ≤ 17976931348623158 * 10 ^ (292 - e).toNat ∧
      x = .tuple #[.integer s, .integer c, .integer e] := by
  simp only [«to_float_nearest:requires/1», Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨rx, h1⟩, h2⟩ := h
  obtain ⟨s, c, e, hs, rfl⟩ := finite_spec rx
  simp only [Erlang.erlang.«element/2»] at h1
  have h1' : Erlang.erlang.«/=/2» (.integer c) (.integer 0) = .ok (.atom "true") := h1
  have c0 : c ≠ 0 := by
    intro h; subst h; simp [Erlang.erlang.«/=/2_integers», Term.false] at h1'
  rw [«within_double?/1»] at h2
  rw [show (Term.map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "sign", .integer 1),
      (.atom "coef", .integer c), (.atom "exp", .integer e)]) = dec 1 c e from rfl] at h2
  simp only [pure_bind, lw_value_compare, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true] at h2
  obtain ⟨l, r⟩ := h2
  have l' := lw_icmp_ne_lt _ _ (lw_ne_atom _ _ l)
  have r' := lw_icmp_ne_gt _ _ (lw_ne_atom _ _ r)
  rw [show e - -324 = e + 324 by omega] at l'
  have l'' : ((22250738585072014 * 10 ^ (-324 - e).toNat : Nat) : Int) ≤ ((c * 10 ^ (e + 324).toNat : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]; exact l'
  have r'' : ((c * 10 ^ (e - 292).toNat : Nat) : Int) ≤ ((17976931348623158 * 10 ^ (292 - e).toNat : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]; exact r'
  refine ⟨s, c, e, hs, by omega, Int.ofNat_le.mp l'', Int.ofNat_le.mp r'', rfl⟩

open Elixir.Decimal.FloatLawsTest in
theorem to_float_nearest (x : Term) (requires : «to_float_nearest:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «to_float_nearest:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨s, c, e, hs, c1, lo, hi, rfl⟩ := lw_req requires
  refine from_depth_one fun n => ?_
  have tf : ∃ v : Term.FiniteFloat,
      Elixir.Decimal.«to_float/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s c e) =
        .ok (.float v) ∧ v.negative = decide (s = -1) ∧ Mid (dval c e) v := by
    by_cases fast : c ≤ 2 ^ 53 ∧ -22 ≤ e ∧ e ≤ 22
    · exact fast_code _ s hs c e c1 fast.1 fast.2.1 fast.2.2
    · exact general_code _ _ (ofTable_inner _ n) s hs c e c1 fast lo hi
  obtain ⟨v, hv, sign, mid⟩ := tf
  simp only [Lynx.apply_eq, «to_float_nearest:ensures/1», decimal_tuple, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, hv, nearest_code s hs c e v sign mid, Lynx.sequential_ok]

end DecimalLaws
