module

public import Lynx
public import DecimalLaws.Common
public import DecimalLaws.Context1
public import DecimalLaws.Ctx5
public import DecimalLaws.Finite
public import Elixir.Decimal
public import Elixir.Decimal.SpecialsLawsTest
public import Erlang.program

@[expose] public section

open Lynx

/-!
NaN and infinity operands of `add/2`, `mult/2`, `div/2`, `max/2`, `min/2` and
`compare/2`, and of the comparisons, predicates, `negate/1` and `abs/1`. Their
first clauses match them before any clause that computes, so each law unfolds
one call to the clause that returns. The clause lemmas take the NaN or infinity
as whatever `nan/1` or `infinity/1` returns, so they do not depend on the entry
order of the helpers' map literals.

`mult/2` raises on a zero coefficient times an infinity before it reaches the
clauses that multiply by an infinity, so `infinity_mult` takes a nonzero
coefficient `k + 1`. The dispatched functions take one level of call depth to
match their clauses, so the laws are proven at every depth from 1. `sub/2` takes
one more level to call `add/2`, with the sign of a finite subtrahend flipped and
a NaN subtrahend as is, so `nan_sub` is proven at every depth from 2.

`max/2` and `min/2` return the first of two NaNs, and with one NaN operand they
return the other operand passed through `context/1`. `apply_context/1` calls
`context/1` directly, one call level above the one `max/2` and `min/2` call it
from, so `nan_max_min` needs the value `context/1` returns at every dispatcher
(`ctx1_writes_all`).

`negate/1` and `abs/1` pass an infinity to `context/1`, which reads the context
from the process dictionary and returns the infinity unchanged without
signalling, so `special_signs` is proven with `Writes` from every good
environment.
-/

namespace DecimalLaws

open Elixir.Decimal Elixir.Decimal.SpecialsLawsTest

/-- Look up the keys that clause patterns match in literal maps, with the given
extra simp lemmas. -/
syntax "sp_maps" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sp_maps) => `(tactic| sp_maps [])
  | `(tactic| sp_maps [$hs,*]) =>
    `(tactic| dl_maps [Bool.cond_true, Bool.cond_false, Int.natCast_zero, Lynx.Result.pure_eq_ok, $hs,*])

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
    «max/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n) (dec t c e) := by
  sp_clause «max/2» hm

theorem max_nan_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «max/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n) (dec t c e) := by
  sp_clause «max/2» hm

theorem min_nan_l (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «min/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m (dec t c e) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n) (dec t c e) := by
  sp_clause «min/2» hm

theorem min_nan_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «min/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) m =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n) (dec t c e) := by
  sp_clause «min/2» hm

theorem max_nan_nan (n : Nat) (s s' m m' : Term) (hm : «nan/1» s = .ok m) (hm' : «nan/1» s' = .ok m') :
    «max/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m m' = .ok m := by
  simp only [«nan/1», pure, Except.pure, Except.ok.injEq] at hm'
  subst hm'
  sp_clause «max/2» hm

theorem min_nan_nan (n : Nat) (s s' m m' : Term) (hm : «nan/1» s = .ok m) (hm' : «nan/1» s' = .ok m') :
    «min/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m m' = .ok m := by
  simp only [«nan/1», pure, Except.pure, Except.ok.injEq] at hm'
  subst hm'
  sp_clause «min/2» hm

theorem apply_context_dec (d : Dispatcher) (t : Int) (c : Nat) (e : Int) :
    «apply_context/1» d (dec t c e) = «context/1» d (dec t c e) := by
  rw [«apply_context/1»]
  dl_maps

/-- `context/1` of a finite decimal returns one value at every dispatcher. This is
`ctx4_writes_all` of `shared/rounded` without a sticky bit, which this group
can't import because it needs helpers its laws don't translate. -/
theorem ctx1_writes_all (s : Int) (c : Nat) (e : Int) :
    ∃ v : Term, ∀ d : Dispatcher, Writes («context/1» d (dec s c e)) v := by
  suffices h : ∃ v : Term, ∀ (d : Dispatcher) (G : List String),
      Writes («context/4» d (dec s c e) .nil (.atom "false") (ctxF (atoms G))) v by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, fun d => context1_writes4 d _ v (hv d)⟩
  by_cases c0 : c = 0
  · subst c0
    obtain ⟨R, ES, hES, hx, -⟩ := exponent_limits_ok s 0 e 1 .nil s 0 e false
    obtain ⟨S, hS, hm⟩ := merge_signals_ok [] ES (Or.inl rfl) hES
    refine ⟨R, fun d G => ?_⟩
    simp only [boolT_false, Int.natCast_zero, Int.natCast_one] at hx hm
    simp only [«context/4», ctx_keys_struct, «context/5», Int.natCast_zero, dec_keys_coef,
      Term.atom.injEq, String.reduceEq, imp_self, exponent_limits_flags, hx, ofExcept_ok_bind]
    simp only [atoms_nil] at hm
    simp only [hm, ofExcept_ok_bind]
    exact handle_error_finish d S G hS R _ rfl
  · have c0' : (c : Int) ≠ 0 := by omega
    have rband (a b : Bool) :
        (Result.ok (boolT a) : Result Term).andAlso (Result.ok (boolT b)) = Result.ok (boolT (a && b)) := by
      cases a <;> cases b <;> rfl
    by_cases fits : (ndig c : Int) ≤ 34 ∧ ¬ (6144 < e + ndig c - 1) ∧ ¬ (e + ndig c - 1 < -6143)
    · refine ⟨dec s c e, fun d G => ?_⟩
      simp only [«context/4», ctx_keys_struct, «context/5», dec_keys_coef, Term.atom.injEq, String.reduceEq,
        imp_self]
      split
      · rename_i heq; simp at heq; omega
      · simp only [dec_keys3, Result.guard_eq, Result.tryWith_ok, Term.isMember,
          atom_equalExact, String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false,
          ite_true, coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers»,
          Erlang.erlang.«-/2_integers», ctx_keys_precision, ctx_keys_emax, ctx_keys_emin, Result.pure_eq_ok,
          cmp_le, above_emax_int, below_emin_int, not_bool, ctx_keys_rounding, rband]
        simp only [fits, decide_true, decide_false, Bool.not_false, Bool.and_self, boolT]
        exact writes_ok _
    · obtain ⟨q, e', PS, dg, hq, hPS, hp, -⟩ :=
        precision_ok s c e (.integer (ndig c)) (ndig c) (Or.inr ⟨rfl, rfl⟩) false
      obtain ⟨qn, rfl⟩ := Int.eq_ofNat_of_zero_le hq
      obtain ⟨R, ES, hES, hx, -⟩ := exponent_limits_ok s qn e' dg .nil s c e false
      obtain ⟨S, hS, hm⟩ := merge_signals_ok PS ES hPS hES
      refine ⟨R, fun d G => ?_⟩
      have nf : (decide ((ndig c : Int) ≤ 34) && !decide (6144 < e + ndig c - 1) &&
          !decide (e + ndig c - 1 < -6143)) = false := by
        by_cases h1 : (ndig c : Int) ≤ 34 <;> by_cases h2 : (6144 : Int) < e + ndig c - 1 <;>
          by_cases h3 : e + ndig c - 1 < (-6143 : Int) <;> simp [h1, h2, h3] <;> omega
      simp only [boolT_false] at hp hx
      simp only [«context/4», ctx_keys_struct, «context/5», dec_keys_coef, Term.atom.injEq, String.reduceEq,
        imp_self]
      split
      · rename_i heq; simp at heq; omega
      · simp only [dec_keys3, Result.guard_eq, Result.tryWith_ok, Term.isMember,
          atom_equalExact, String.reduceEq, decide_false, decide_true, Bool.false_eq_true, ite_false,
          ite_true, coef_length_nat, Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers»,
          Erlang.erlang.«-/2_integers», ctx_keys_precision, ctx_keys_emax, ctx_keys_emin, Result.pure_eq_ok,
          cmp_le, above_emax_int, below_emin_int, not_bool, ctx_keys_rounding, rband, nf, boolT_false]
        simp only [hp, ofExcept_ok_bind, exponent_limits_flags, hx, hm]
        exact handle_error_finish d S G hS R _ rfl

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

theorem sub_nan_l (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «sub/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 2)) m (dec t c e) = .ok m := by
  have ha := add_nan_l n s (-t) c e m hm
  have hu : Erlang.maps.«update/3» (.atom "sign") (.integer (-t)) (dec t c e) = .ok (dec (-t) c e) := by
    simp [Erlang.maps.«update/3», Term.mapPut, dec]
  simp only [«nan/1», pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  rw [ofTable_succ, «sub/2».eq_def]
  dsimp only [Dispatcher.step]
  sp_maps [Erlang.erlang.«-/1_integer», Result.ofExcept_ok, rok_bind, is_map_dec, Result.guard_eq,
    Result.tryWith_ok, hu, Term.true]
  exact ha

theorem sub_nan_r (n : Nat) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term)
    (hm : «nan/1» s = .ok m) :
    «sub/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 2)) (dec t c e) m = .ok m := by
  have ha := add_nan_r n s t c e m hm
  simp only [«nan/1», pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  rw [ofTable_succ, «sub/2».eq_def]
  dsimp only [Dispatcher.step]
  sp_maps
  exact ha

theorem nan_sub (s x : Term) (requires : «nan_sub:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_sub:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  sp_close «nan_sub:ensures/2» [hm, sub_nan_l n s t c e m hm, sub_nan_r n s t c e m hm]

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

/-- `andalso` of a left operand that returns `true` returns what its right operand returns. -/
theorem writes_andAlso {l r : Result Term} {v : Term} (b : Bool) (hl : Writes l Term.true) (hr : Writes r v) :
    Writes (Result.andAlso l r b) v :=
  writes_bind hl hr

theorem nan_max_min (s x : Term) (requires : «nan_max_min:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_max_min:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  obtain ⟨v, hv⟩ := ctx1_writes_all t c e
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  have eq : Writes («context/1» (Dispatcher.ofTable Erlang.program.fun_table n) (dec t c e) >>= fun a =>
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec t c e) >>= fun b =>
        Result.ofExcept (Erlang.erlang.«==/2» a b)) Term.true := by
    refine writes_bind (hv _) (writes_bind (hv _) ?_)
    simp only [Erlang.erlang.«==/2_self», Result.ofExcept_ok]
    exact writes_ok _
  apply seq_writes
  simp only [Lynx.apply_eq, «nan_max_min:ensures/2», hm, decimal_tuple, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, max_nan_l n s t c e m hm, max_nan_r n s t c e m hm, min_nan_l n s t c e m hm,
    min_nan_r n s t c e m hm, apply_context_dec]
  refine writes_bind (hv _) (writes_bind (hv _) ?_)
  simp only [Erlang.erlang.«==/2_self», Lynx.Result.ofExcept_ok, Term.true, rand_true]
  exact writes_andAlso _ (writes_andAlso _ eq eq) eq

theorem nan_nan_max_min (s t : Term) (_requires : «nan_nan_max_min:requires/2» s t = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_nan_max_min:ensures/2» Erlang.program.fun_table depth s t) =
        Lynx.Outcome.ok Term.true := by
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, «nan/1» t = .ok p := ⟨_, rfl⟩
  sp_close «nan_nan_max_min:ensures/2» [hm, hp, max_nan_nan n s t m p hm hp, min_nan_nan n s t m p hm hp]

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

/-- Unfold the clauses of a translated function that takes no call level down to
the one that matches a NaN or infinity built by the law group's helpers. -/
macro "sp_direct" f:ident h:ident : tactic =>
  `(tactic| (simp only [«nan/1», «infinity/1», pure, Except.pure, Except.ok.injEq] at $h:ident
             subst $h:ident
             rw [$(Lean.mkIdent (f.getId ++ `eq_def)):ident]
             sp_maps
             all_goals (try split) <;> simp_all))

theorem eq_nan_l (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «eq?/2» d m (dec t c e) = .ok Term.false := by
  sp_direct «eq?/2» hm

theorem eq_nan_r (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «eq?/2» d (dec t c e) m = .ok Term.false := by
  sp_direct «eq?/2» hm

theorem lt_nan_l (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «lt?/2» d m (dec t c e) = .ok Term.false := by
  sp_direct «lt?/2» hm

theorem lt_nan_r (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «lt?/2» d (dec t c e) m = .ok Term.false := by
  sp_direct «lt?/2» hm

theorem gt_nan_l (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «gt?/2» d m (dec t c e) = .ok Term.false := by
  sp_direct «gt?/2» hm

theorem gt_nan_r (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «gt?/2» d (dec t c e) m = .ok Term.false := by
  sp_direct «gt?/2» hm

theorem lte_nan_l (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «lte?/2» d m (dec t c e) = .ok Term.false := by
  sp_direct «lte?/2» hm

theorem lte_nan_r (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «lte?/2» d (dec t c e) m = .ok Term.false := by
  sp_direct «lte?/2» hm

theorem gte_nan_l (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «gte?/2» d m (dec t c e) = .ok Term.false := by
  sp_direct «gte?/2» hm

theorem gte_nan_r (d : Dispatcher) (s : Term) (t : Int) (c : Nat) (e : Int) (m : Term) (hm : «nan/1» s = .ok m) :
    «gte?/2» d (dec t c e) m = .ok Term.false := by
  sp_direct «gte?/2» hm

theorem not_false : Erlang.erlang.«not/1» (.atom "false") = .ok Term.true := id rfl

theorem nan_equal (s x : Term) (requires : «nan_equal:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_equal:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  sp_close «nan_equal:ensures/2» [hm, «equal?/2», eq_nan_l _ s t c e m hm, eq_nan_r _ s t c e m hm, not_false,
    Term.false]

theorem nan_order (s x : Term) (requires : «nan_order:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «nan_order:ensures/2» Erlang.program.fun_table depth s x) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  sp_close «nan_order:ensures/2» [hm, lt_nan_l _ s t c e m hm, lt_nan_r _ s t c e m hm,
    gt_nan_l _ s t c e m hm, gt_nan_r _ s t c e m hm, lte_nan_l _ s t c e m hm, lte_nan_r _ s t c e m hm,
    gte_nan_l _ s t c e m hm, gte_nan_r _ s t c e m hm, not_false, Term.false]

theorem nan_nan (s m : Term) (hm : «nan/1» s = .ok m) : «nan?/1» m = .ok Term.true := by
  sp_direct «nan?/1» hm

theorem nan_inf (s m : Term) (hm : «infinity/1» s = .ok m) : «nan?/1» m = .ok Term.false := by
  sp_direct «nan?/1» hm

theorem nan_dec (t : Int) (c : Nat) (e : Int) : «nan?/1» (dec t c e) = .ok Term.false := by
  rw [«nan?/1».eq_def]
  sp_maps
  all_goals (try split) <;> simp_all

theorem inf_inf (s m : Term) (hm : «infinity/1» s = .ok m) : «inf?/1» m = .ok Term.true := by
  sp_direct «inf?/1» hm

theorem inf_nan (s m : Term) (hm : «nan/1» s = .ok m) : «inf?/1» m = .ok Term.false := by
  sp_direct «inf?/1» hm

theorem inf_dec (t : Int) (c : Nat) (e : Int) : «inf?/1» (dec t c e) = .ok Term.false := by
  rw [«inf?/1».eq_def]
  sp_maps
  all_goals (try split) <;> simp_all

theorem integer_nan (n : Nat) (s m : Term) (hm : «nan/1» s = .ok m) :
    «integer?/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m = .ok Term.false := by
  simp only [«nan/1», pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  rw [ofTable_succ, «integer?/1».eq_def]
  dsimp only [Dispatcher.step]
  sp_maps [pure, Except.pure, Term.false]

theorem integer_inf (n : Nat) (s m : Term) (hm : «infinity/1» s = .ok m) :
    «integer?/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m = .ok Term.false := by
  simp only [«infinity/1», pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  rw [ofTable_succ, «integer?/1».eq_def]
  dsimp only [Dispatcher.step]
  sp_maps [pure, Except.pure, Term.false]

theorem special_predicates (s x : Term) (requires : «special_predicates:requires/2» s x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «special_predicates:ensures/2» Erlang.program.fun_table depth s x = .ok Term.true := by
  obtain ⟨-, t, c, e, -, rfl⟩ := specials_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, «infinity/1» s = .ok p := ⟨_, rfl⟩
  simp only [Lynx.apply_eq, «special_predicates:ensures/2», hm, hp, decimal_tuple, Lynx.Except.ok_bind,
    nan_nan s m hm, nan_inf s p hp, nan_dec, inf_inf s p hp, inf_nan s m hm, inf_dec, integer_nan n s m hm,
    integer_inf n s p hp, Erlang.erlang.«not/1», Term.true, Term.false, Lynx.Except.andAlso_true]

theorem update_sign_inf (s v m m' : Term) (hm : «infinity/1» s = .ok m) (hm' : «infinity/1» v = .ok m') :
    Erlang.maps.«update/3» (.atom "sign") v m = .ok m' := by
  simp only [«infinity/1», pure, Except.pure, Except.ok.injEq] at hm hm'
  subst hm hm'
  rfl

theorem precision_inf (s m : Term) (hm : «infinity/1» s = .ok m) (dg p r b : Term) :
    «precision/5» m dg p r b = .ok (.tuple #[m, .nil, .integer 0]) := by
  sp_direct «precision/5» hm

theorem exponent_limits_inf (s m : Term) (hm : «infinity/1» s = .ok m) (dg F u b : Term) :
    «exponent_limits/5» m dg (ctxF F) u b = .ok (.tuple #[m, .nil]) := by
  sp_direct «exponent_limits/5» hm

/-- `context/1` returns an infinity unchanged and signals nothing. -/
theorem context_inf (d : Dispatcher) (s m : Term) (hm : «infinity/1» s = .ok m) :
    Writes («context/1» d m) m := by
  simp only [«context/1», «context/2», «context/3»]
  apply writes_ctx_get
  intro G
  have h5 : «context/5» d m .nil (.atom "false") (ctxF (atoms G)) (.atom "nil") = .ok m := by
    have hp := precision_inf s m hm
    have hx := exponent_limits_inf s m hm
    simp only [«infinity/1», pure, Except.pure, Except.ok.injEq] at hm
    subst hm
    rw [«context/5».eq_def]
    simp only [ctx_keys_struct, ctx_keys_precision, ctx_keys_rounding, Term.atom.injEq, String.reduceEq,
      imp_self]
    sp_maps [hp, hx, Lynx.Result.ok_bind, Lynx.Result.ofExcept_ok]
    all_goals (try split) <;> simp_all [«merge_signals/3», «handle_error/4»]
  simp only [«context/4», ctx_keys_struct, h5]
  exact writes_ok _

theorem negate_nan (n : Nat) (s m : Term) (hm : «nan/1» s = .ok m) :
    «negate/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m = .ok m := by
  sp_clause «negate/1» hm

theorem negate_inf (n : Nat) (s v m m' : Term) (hv : Erlang.erlang.«-/1» s = .ok v)
    (hm : «infinity/1» s = .ok m) (hm' : «infinity/1» v = .ok m') :
    Writes («negate/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) m) m' := by
  have hu := update_sign_inf s v m m' hm hm'
  have hc := context_inf (Dispatcher.ofTable Erlang.program.fun_table n) v m' hm'
  simp only [«infinity/1», pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  rw [ofTable_succ, «negate/1».eq_def]
  dsimp only [Dispatcher.step]
  sp_maps [hv, hu, Result.ofExcept_ok, rok_bind, Result.guard_eq, Erlang.erlang.«is_map/1», Result.tryWith_ok]
  all_goals (try split) <;> simp_all

theorem abs_nan (d : Dispatcher) (s m : Term) (hm : «nan/1» s = .ok m) : «abs/1» d m = .ok m := by
  sp_direct «abs/1» hm

theorem abs_inf (d : Dispatcher) (s m m1 : Term) (hm : «infinity/1» s = .ok m)
    (hm1 : «infinity/1» (.integer 1) = .ok m1) :
    Writes («abs/1» d m) m1 := by
  have hu := update_sign_inf s (.integer 1) m m1 hm hm1
  have hc := context_inf d (.integer 1) m1 hm1
  simp only [«infinity/1», pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  rw [«abs/1».eq_def]
  sp_maps [hu, Result.ofExcept_ok, rok_bind, Result.guard_eq, Erlang.erlang.«is_map/1», Result.tryWith_ok]
  all_goals (try split) <;> simp_all

theorem positive_nan (s m : Term) (hm : «nan/1» s = .ok m) : «positive?/1» m = .ok Term.false := by
  sp_direct «positive?/1» hm

theorem negative_nan (s m : Term) (hm : «nan/1» s = .ok m) : «negative?/1» m = .ok Term.false := by
  sp_direct «negative?/1» hm

theorem positive_inf (m : Term) (hm : «infinity/1» (.integer 1) = .ok m) : «positive?/1» m = .ok Term.true := by
  sp_direct «positive?/1» hm

theorem negative_inf (m : Term) (hm : «infinity/1» (.integer (-1)) = .ok m) : «negative?/1» m = .ok Term.true := by
  sp_direct «negative?/1» hm

theorem special_signs (s : Term) (requires : «special_signs:requires/1» s = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «special_signs:ensures/1» Erlang.program.fun_table depth s) =
        Lynx.Outcome.ok Term.true := by
  have hs := sign_spec requires
  refine from_depth_one fun n => ?_
  obtain ⟨v, hv⟩ : ∃ v, Erlang.erlang.«-/1» s = .ok v := by rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, «nan/1» s = .ok m := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, «infinity/1» s = .ok p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, «infinity/1» v = .ok q := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p, «infinity/1» (.integer 1) = .ok p := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q, «infinity/1» (.integer (-1)) = .ok q := ⟨_, rfl⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «special_signs:ensures/1», Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, hm, hp,
    hq, hp1, hq1, hv, negate_nan n s m hm, abs_nan _ s m hm, positive_nan s m hm, negative_nan s m hm,
    positive_inf p1 hp1, negative_inf q1 hq1, not_false, Erlang.erlang.«==/2_self», Term.true, Term.false,
    rand_true]
  refine writes_andAlso _ (writes_andAlso _ (writes_andAlso _ (writes_andAlso _ (writes_andAlso _
    (writes_andAlso _ ?_ ?_) (writes_ok _)) (writes_ok _)) (writes_ok _)) (writes_ok _)) (writes_ok _)
  · refine writes_bind (negate_inf n s v p q hv hp hq) ?_
    simp only [Erlang.erlang.«==/2_self», Lynx.Result.ofExcept_ok]
    exact writes_ok _
  · refine writes_bind (abs_inf _ s p p1 hp hp1) ?_
    simp only [Erlang.erlang.«==/2_self», Lynx.Result.ofExcept_ok]
    exact writes_ok _

end DecimalLaws
