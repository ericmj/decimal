module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.IntegerLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Basic
public import DecimalLaws.Run

@[expose] public section

open Lynx

/-!
The laws of `Decimal.new/1` with `to_integer/1`, and of `div_int/2`, `rem/2` and
`div_rem/2` on integers below `10 ^ 34` in magnitude. Each division law runs its
calls from the fresh process dictionary, which none of them writes
(`div_int_run`, `rem_run`, `div_rem_run`); the quotient sign times the quotient
of the magnitudes is `Int.tdiv` (`tdiv_spec`) and the dividend's sign times the
remainder of the magnitudes is `Int.tmod` (`tmod_spec`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem is_integer_spec {x : Term} (h : Erlang.erlang.«is_integer/1» x = .ok Term.true) :
    ∃ i : Int, x = .integer i := by
  cases x <;> simp [Erlang.erlang.«is_integer/1»] at h
  exact ⟨_, rfl⟩

theorem sgn_mul (i : Int) : sgn i * (i.natAbs : Int) = i := by
  unfold sgn; split <;> omega

open Elixir.Decimal.IntegerLawsTest Elixir.DecimalLaws in
theorem to_integer_new (x : Term)
    (requires : «to_integer_new:requires/1» x = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «to_integer_new:ensures/1» Erlang.program.fun_table depth x = Except.ok Lynx.Term.true := by
  obtain ⟨i, rfl⟩ := is_integer_spec requires
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «to_integer_new:ensures/1», new_int, to_integer_newT, sgn_mul,
    Lynx.Except.ok_bind, Erlang.erlang.«==/2_integers», ↓reduceIte, Term.«true»]

theorem ofExcept_ok' {α : Type} (v : α) : Result.ofExcept (.ok v) = (.ok v : Result α) := id rfl

theorem rok_bind' {α β : Type} (v : α) (k : α → Result β) : (Result.ok v >>= k) = k v := id rfl

theorem natCast_not_neg (k : Nat) : ¬ ((k : Int) < 0) := by omega

theorem tdiv_spec (i j : Int) :
    qsign (sgn i) (sgn j) * ((i.natAbs : Int) / (j.natAbs : Int)) = i.tdiv j := by
  rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩ <;> rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩ <;>
    simp only [sgn, qsign, Int.natAbs_neg, Int.natAbs_natCast, Int.tdiv_neg, Int.neg_tdiv,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)] <;>
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;>
    simp_all [natCast_not_neg, Nat.pos_iff_ne_zero]

theorem tmod_spec (i j : Int) : sgn i * ((i.natAbs : Int) % (j.natAbs : Int)) = i.tmod j := by
  rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩ <;> rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩ <;>
    simp only [sgn, Int.natAbs_neg, Int.natAbs_natCast, Int.tmod_neg, Int.neg_tmod,
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] <;>
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;>
    simp_all [natCast_not_neg, Nat.pos_iff_ne_zero]

/-- What each division law requires: integers `a` and `b ≠ 0` below `10 ^ 34` in magnitude. -/
def DivReq (a b : Term) : Prop :=
  ∃ i j : Int, a = .integer i ∧ b = .integer j ∧ j ≠ 0 ∧ (i.natAbs : Int) < 10 ^ 34 ∧ (j.natAbs : Int) < 10 ^ 34

theorem req_body (a b : Term)
    (h : Lynx.Except.andAlso
      (Lynx.Except.andAlso
        (Lynx.Except.andAlso
          (Lynx.Except.andAlso (Erlang.erlang.«is_integer/1» a) (Erlang.erlang.«is_integer/1» b))
          (Erlang.erlang.«/=/2» b (Lynx.Term.integer 0)))
        (do
          let x ← Erlang.erlang.«abs/1» a
          Erlang.erlang.«</2» x (Lynx.Term.integer 10000000000000000000000000000000000)))
      (do
        let y ← Erlang.erlang.«abs/1» b
        Erlang.erlang.«</2» y (Lynx.Term.integer 10000000000000000000000000000000000)) = .ok Term.true) :
    DivReq a b := by
  simp only [Term.«true», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hne⟩, hla⟩, hlb⟩ := h
  obtain ⟨i, rfl⟩ := is_integer_spec ha
  obtain ⟨j, rfl⟩ := is_integer_spec hb
  simp only [Erlang.erlang.«/=/2_integers», Erlang.erlang.«abs/1», Lynx.Except.ok_bind,
    Erlang.erlang.«</2_integers»] at hne hla hlb
  refine ⟨i, j, rfl, rfl, ?_, ?_, ?_⟩
  · intro e; simp [e] at hne
  · by_cases q : (i.natAbs : Int) < 10000000000000000000000000000000000
    · simpa using q
    · simp [q] at hla
  · by_cases q : (j.natAbs : Int) < 10000000000000000000000000000000000
    · simpa using q
    · simp [q] at hlb

open Elixir.Decimal.IntegerLawsTest Elixir.DecimalLaws in
theorem div_req {a b : Term} (h : «div_int_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    DivReq a b := req_body a b h

open Elixir.Decimal.IntegerLawsTest Elixir.DecimalLaws in
theorem rem_req {a b : Term} (h : «rem_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    DivReq a b := req_body a b h

open Elixir.Decimal.IntegerLawsTest Elixir.DecimalLaws in
theorem div_rem_req {a b : Term} (h : «div_rem_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    DivReq a b := req_body a b h

theorem tdiv_small (i j : Int) (h : i.natAbs < j.natAbs) : i.tdiv j = 0 := by
  rw [← tdiv_spec, Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.mul_zero]

theorem tmod_small (i j : Int) (h : i.natAbs < j.natAbs) : i.tmod j = i := by
  rw [← tmod_spec, Int.emod_eq_of_lt (by omega) (by omega), sgn_mul]

theorem to_integer_divT (s1 s2 : Int) (c1 c2 : Nat) :
    «to_integer/1» (divT s1 s2 c1 c2) =
      .ok (.integer (if c1 < c2 then 0 else qsign s1 s2 * ((c1 : Int) / c2))) := by
  unfold divT
  split <;> simp only [to_integer_dec, Int.mul_zero]

theorem to_integer_remT (s1 : Int) (c1 c2 : Nat) :
    «to_integer/1» (remT s1 c1 c2) =
      .ok (.integer (if c1 < c2 then s1 * c1 else s1 * ((c1 % c2 : Nat) : Int))) := by
  unfold remT
  split <;> simp only [to_integer_dec, to_integer_newT]

theorem rok_run {α : Type} (v : α) (env : Environment) (ch : List ScheduleChoice) :
    ((Result.ok v : Result α).run env ch).1 = .ok v := by
  simp

open Elixir.Decimal.IntegerLawsTest Elixir.DecimalLaws in
theorem div_int_integers (a b : Term)
    (requires : «div_int_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_int_integers:ensures/2» Erlang.program.fun_table depth a b) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨i, j, rfl, rfl, hj, hi, hj'⟩ := div_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «div_int_integers:ensures/2», new_int, Lynx.Result.ofExcept_ok, rbind_ok,
    Lynx.sequential]
  rw [div_int_run n _ _ _ _ (by omega) hi hj' _ {} [] good_fresh]
  simp only [to_integer_divT, Lynx.Result.ofExcept_ok, rbind_ok, Erlang.erlang.«div/2_integers» _ _ hj,
    Erlang.erlang.«==/2_integers», tdiv_spec]
  by_cases lt : i.natAbs < j.natAbs
  · simp only [lt, ↓reduceIte, tdiv_small i j lt]
    exact rok_run _ _ _
  · simp only [lt, ↓reduceIte]
    exact rok_run _ _ _

open Elixir.Decimal.IntegerLawsTest Elixir.DecimalLaws in
theorem rem_integers (a b : Term)
    (requires : «rem_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «rem_integers:ensures/2» Erlang.program.fun_table depth a b) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨i, j, rfl, rfl, hj, hi, hj'⟩ := rem_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «rem_integers:ensures/2», new_int, Lynx.Result.ofExcept_ok, rbind_ok,
    Lynx.sequential]
  rw [rem_run n _ _ _ _ (by omega) hi hj' _ {} [] good_fresh]
  simp only [to_integer_remT, Lynx.Result.ofExcept_ok, rbind_ok, Erlang.erlang.«rem/2_integers» _ _ hj,
    Erlang.erlang.«==/2_integers», Int.natCast_emod, tmod_spec, sgn_mul]
  by_cases lt : i.natAbs < j.natAbs
  · simp only [lt, ↓reduceIte, tmod_small i j lt]
    exact rok_run _ _ _
  · simp only [lt, ↓reduceIte]
    exact rok_run _ _ _

open Elixir.Decimal.IntegerLawsTest Elixir.DecimalLaws in
theorem div_rem_integers (a b : Term)
    (requires : «div_rem_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «div_rem_integers:ensures/2» Erlang.program.fun_table depth a b) =
        Lynx.Outcome.ok Lynx.Term.true := by
  obtain ⟨i, j, rfl, rfl, hj, hi, hj'⟩ := div_rem_req requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «div_rem_integers:ensures/2», new_int, ofExcept_ok', rok_bind',
    Lynx.sequential]
  rw [div_rem_run n _ _ _ _ (by omega) hi hj' _ {} [] good_fresh]
  rw [div_int_run n _ _ _ _ (by omega) hi hj' _ {} [] good_fresh]
  rw [rem_run n _ _ _ _ (by omega) hi hj' _ {} [] good_fresh]
  simp only [Erlang.erlang.«==/2_self», ofExcept_ok']
  exact rok_run _ _ _

end DecimalLaws
