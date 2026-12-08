module

public import Lynx
public import DecimalLaws.Common
public import DecimalLaws.Finite
public import Elixir.Decimal
public import Elixir.Decimal.SpecialsLawsTest
public import Erlang.program

@[expose] public section

open Lynx

/-!
NaN and infinity operands of `add/2`, `mult/2`, `div/2`, `max/2`, `min/2` and
`compare/2`. Their first clauses match them before any clause that computes,
so each law unfolds one call to the clause that returns. The clause lemmas
take the NaN or infinity as whatever `nan/1` or `infinity/1` returns, so they
do not depend on the entry order of the helpers' map literals.

`mult/2` raises on a zero coefficient times an infinity before it reaches the
clauses that multiply by an infinity, so `infinity_mult` takes a nonzero
coefficient `k + 1`. All the functions take one level of call depth to match
their clauses, so the laws are proven at every depth from 1.
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SpecialsLawsTest

/-- Look up the keys that clause patterns match in literal maps. -/
macro "sp_maps" : tactic =>
  `(tactic| dl_maps [Bool.cond_true, Bool.cond_false, Int.natCast_zero, Lynx.Result.pure_eq_ok])

/-- Unfold the clauses of a translated function down to the one that matches a
NaN or infinity built by the law group's helpers. -/
macro "sp_clause" f:ident h:ident : tactic =>
  `(tactic| (simp only [«nan/1», «infinity/1», pure, Except.pure, Except.ok.injEq] at $h:ident
             subst $h:ident
             rw [ofTable_succ, $(Lean.mkIdent (f.getId ++ `eq_def)):ident]
             dsimp only [Dispatcher.step]
             sp_maps
             all_goals (split <;> simp_all)))

theorem sign_spec {s : Term}
    (h : Except.ok (Term.isMember s [.integer 1, .integer (-1)]) =
      (Except.ok (.atom "true") : Except Exception Term)) :
    s = .integer 1 ∨ s = .integer (-1) := by
  simp only [Term.isMember_cons, Term.compareExact_eq_integer, Term.isMember_nil] at h
  by_cases h1 : s = .integer 1
  · exact .inl h1
  · by_cases h2 : s = .integer (-1)
    · exact .inr h2
    · simp [h1, h2] at h

theorem specials_spec {s x : Term}
    (h : Lynx.Except.andAlso (.ok (Term.isMember s [.integer 1, .integer (-1)]))
      (Elixir.DecimalLaws.«finite?/1» x) = .ok Term.true) :
    (s = .integer 1 ∨ s = .integer (-1)) ∧
      ∃ t : Int, ∃ c : Nat, ∃ e : Int, (t = 1 ∨ t = -1) ∧ x = .tuple #[.integer t, .integer c, .integer e] := by
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
  exact ⟨sign_spec h.1, finite_spec h.2⟩

theorem from_depth_one {P : Nat → Prop} (h : ∀ n, P (n + 1)) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth → P depth :=
  ⟨1, fun depth hd => by obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩; exact h n⟩

theorem add_nan_l (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «add/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) = .ok m := by
  sp_clause «add/2» hm

theorem add_nan_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «add/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m = .ok m := by
  sp_clause «add/2» hm

theorem mult_nan_l (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) = .ok m := by
  sp_clause «mult/2» hm

theorem mult_nan_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m = .ok m := by
  sp_clause «mult/2» hm

theorem div_nan_l (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «div/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) = .ok m := by
  sp_clause «div/2» hm

theorem div_nan_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «div/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m = .ok m := by
  sp_clause «div/2» hm

theorem max_nan_l (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «max/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) = .ok (dec t c e) := by
  sp_clause «max/2» hm

theorem max_nan_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «max/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m = .ok (dec t c e) := by
  sp_clause «max/2» hm

theorem min_nan_l (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «min/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) = .ok (dec t c e) := by
  sp_clause «min/2» hm

theorem min_nan_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «min/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m = .ok (dec t c e) := by
  sp_clause «min/2» hm

theorem add_inf_l (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «infinity/1» s = .ok m) :
    «add/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) = .ok m := by
  sp_clause «add/2» hm

theorem add_inf_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «infinity/1» s = .ok m) :
    «add/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m = .ok m := by
  sp_clause «add/2» hm

theorem compare_pos_inf_l (n : Nat) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «infinity/1» (.integer 1) = .ok m) :
    «compare/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) = .ok (.atom "gt") := by
  sp_clause «compare/2» hm

theorem compare_neg_inf_l (n : Nat) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «infinity/1» (.integer (-1)) = .ok m) :
    «compare/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) = .ok (.atom "lt") := by
  sp_clause «compare/2» hm

theorem compare_pos_inf_r (n : Nat) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «infinity/1» (.integer 1) = .ok m) :
    «compare/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m = .ok (.atom "lt") := by
  sp_clause «compare/2» hm

theorem compare_neg_inf_r (n : Nat) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «infinity/1» (.integer (-1)) = .ok m) :
    «compare/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m = .ok (.atom "gt") := by
  sp_clause «compare/2» hm

/-- `mult/2` of an infinity built by `infinity/1` and a nonzero decimal, on
either side, reaches the clause that builds the infinity of the product's sign. -/
theorem mult_inf (n : Nat) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (k : Nat) (e : Int)
    (m : Term) (hm : «infinity/1» (.integer s) = .ok m) :
    (∃ v, «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t (k + 1 : Nat) e) = .ok v ∧
      «infinite?/2» v (.integer (s * t)) = .ok Term.true) ∧
    (∃ v, «mult/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t (k + 1 : Nat) e) m = .ok v ∧
      «infinite?/2» v (.integer (s * t)) = .ok Term.true) := by
  simp only [«infinity/1», pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  rw [ofTable_succ]
  refine ⟨?_, ?_⟩ <;> rw [«mult/2».eq_def] <;> dsimp only [Dispatcher.step] <;>
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> sp_maps <;> split
  all_goals first
    | (simp_all; done)
    | simp only [Erlang.erlang.«==/2_integers», Erlang.erlang.«+/2_integers», Lynx.Result.ofExcept_ok,
        Lynx.Result.ok_bind, Int.reduceEq, ↓reduceIte, Term.true, Term.false]
      refine ⟨_, rfl, ?_⟩
      unfold «infinite?/2»
      sp_maps
      simp only [Int.reduceMul, Int.reduceNeg, Erlang.erlang.«=:=/2_self», Term.true, guard_true]
      rfl

theorem infinity_mult_spec {s x : Term} (h : «infinity_mult:requires/2» s x = .ok Term.true) :
    ∃ a t : Int, ∃ k : Nat, ∃ e : Int, (a = 1 ∨ a = -1) ∧ (t = 1 ∨ t = -1) ∧ s = .integer a ∧
      x = .tuple #[.integer t, .integer (k + 1 : Nat), .integer e] := by
  simp only [«infinity_mult:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨t, c, e, ht, rfl⟩ := finite_spec h2
  simp [Erlang.erlang.«element/2»] at h3
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  rcases sign_spec h1 with rfl | rfl
  · exact ⟨1, t, k, e, .inl rfl, ht, rfl, rfl⟩
  · exact ⟨-1, t, k, e, .inr rfl, ht, rfl, rfl⟩

theorem element_one (a b c : Term) : Erlang.erlang.«element/2» (.integer 1) (.tuple #[a, b, c]) = .ok a :=
  id rfl

/-- Close a law whose calls the clause lemmas in `hs` reduce to equal terms. -/
macro "sp_close" ens:ident " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Lynx.apply_eq, $ens:ident, decimal_tuple, Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind,
      Erlang.erlang.«==/2_self», Term.true, rand_true, Lynx.sequential_ok, $hs,*])

theorem nan_add (s x : Term) (requires : «nan_add:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_add:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  sp_close «nan_add:ensures/2» [hm, add_nan_l n s t c e m hm, add_nan_r n s t c e m hm]

theorem nan_mult (s x : Term) (requires : «nan_mult:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_mult:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  sp_close «nan_mult:ensures/2» [hm, mult_nan_l n s t c e m hm, mult_nan_r n s t c e m hm]

theorem nan_div (s x : Term) (requires : «nan_div:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_div:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  sp_close «nan_div:ensures/2» [hm, div_nan_l n s t c e m hm, div_nan_r n s t c e m hm]

theorem nan_max_min (s x : Term) (requires : «nan_max_min:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_max_min:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  sp_close «nan_max_min:ensures/2» [hm, max_nan_l n s t c e m hm, max_nan_r n s t c e m hm,
    min_nan_l n s t c e m hm, min_nan_r n s t c e m hm]

theorem infinity_add (s x : Term) (requires : «infinity_add:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «infinity_add:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «infinity/1» s = .ok m := ⟨_, rfl⟩
  sp_close «infinity_add:ensures/2» [hm, add_inf_l n s t c e m hm, add_inf_r n s t c e m hm]

theorem infinity_mult (s x : Term) (requires : «infinity_mult:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «infinity_mult:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨a, t, k, e, ha, ht, rfl, rfl⟩ := infinity_mult_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «infinity/1» (.integer a) = .ok m := ⟨_, rfl⟩
  obtain ⟨⟨v, hv, hinf⟩, ⟨w, hw, hinf'⟩⟩ := mult_inf n a t ha ht k e m hm
  simp only [Term.true] at hinf hinf'
  sp_close «infinity_mult:ensures/2» [hm, hv, hw, element_one, Erlang.erlang.«*/2_integers», hinf, hinf']

theorem infinity_compare (x : Term) (requires : «infinity_compare:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «infinity_compare:ensures/1» Erlang.program.fun_table depth x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨t, c, e, -, rfl⟩ := finite_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨p, hp⟩ : ∃ p, «infinity/1» (.integer 1) = .ok p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, «infinity/1» (.integer (-1)) = .ok q := ⟨_, rfl⟩
  sp_close «infinity_compare:ensures/1» [hp, hq, compare_pos_inf_l n t c e p hp, compare_neg_inf_l n t c e q hq,
    compare_pos_inf_r n t c e p hp, compare_neg_inf_r n t c e q hq]

end DecimalLaws
