module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx
public import DecimalLaws.Division
public import Erlang.program

@[expose] public section

set_option linter.unusedSimpArgs false

open Lynx

/-!
`Decimal.div_int/2`, `rem/2` and `div_rem/2` on the structs `new/1` builds from
integers below `10 ^ 34` in magnitude, with a nonzero divisor. Each reads the
context from the process dictionary once, which holds the default context with
some flags (`Good`), and returns without writing it: the quotient comes from
`integer_division/6` (`intdiv_spec`), and `context/4` returns the zero quotient
and the remainder as they are (`ctx4_dec`, `ctx4_new`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The process dictionary entry `key` as `erlang:get/1` returns it. -/
def lookupD (env : Environment) (key : Term) : Term :=
  (env.pdict.findSome? fun (stored, value) =>
    if Term.equalExact (Term.fuel key stored) key stored then some value else none).getD (.atom "undefined")

/-- The context `Decimal.Context.get/0` reads. -/
def readCtx (env : Environment) : Term :=
  match lookupD env (.atom "$decimal_context") with
  | .atom "undefined" => ctxT .nil
  | v => v

theorem ctx_get_bind {α : Type} (d : Dispatcher) (k : Term → Result α) :
    (Elixir.Decimal.Context.«get/0» d >>= k) = Result.get (fun env => k (readCtx env)) := by
  show Result.get _ = Result.get _
  congr 1
  funext env
  simp only [readCtx, lookupD, Result.bind]
  split <;> (rename_i heq; simp only [heq]; rfl)

/-- The process dictionary holds the default context with some flags, or none. -/
def Good (env : Environment) : Prop := ∃ f : Term, readCtx env = ctxT f

theorem good_fresh : Good {} := ⟨.nil, rfl⟩

/-- The sign of a quotient. -/
abbrev qsign (s1 s2 : Int) : Int := if s1 = s2 then 1 else -1

/-- What `div_int/2` returns. -/
abbrev divT (s1 s2 : Int) (c1 c2 : Nat) : Term :=
  if c1 < c2 then dec (qsign s1 s2) 0 0 else dec (qsign s1 s2) ((c1 : Int) / c2) 0

theorem div_int_run (n : Nat) (s1 s2 : Int) (c1 c2 : Nat) (h2 : 0 < c2) (h1 : (c1 : Int) < 10 ^ 34)
    (h2' : (c2 : Int) < 10 ^ 34) {α : Type} (k : Term → Result α) (env : Environment)
    (ch : List ScheduleChoice) (hg : Good env) :
    ((«div_int/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) >>= k).run
      env ch) = (k (divT s1 s2 c1 c2)).run env ch := by
  obtain ⟨f, hg⟩ := hg
  have hd : Dispatcher.ofTable Erlang.program.fun_table (n + 1) =
      Dispatcher.step Erlang.program.fun_table (some (Dispatcher.ofTable Erlang.program.fun_table n)) := rfl
  rw [hd, «div_int/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  split
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    simp only [Erlang.erlang.«==/2_integers», Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc]
    by_cases hs : s1 = s2 <;>
      simp only [hs, ↓reduceIte, Term.«true», Term.«false», Lynx.Result.pure_eq_ok, rbind_ok, bind_assoc,
        ctx_get_bind, Result.get_continuation_apply, hg] <;>
      dl_maps <;>
      simp only [Lynx.Result.pure_eq_ok, rbind_ok, intdiv_spec _ c1 c2 h2 h1 h2', Lynx.Result.ofExcept_ok] <;>
      by_cases lt : c1 < c2 <;>
      simp only [lt, ↓reduceIte, rbind_ok, Erlang.erlang.«-/2_integers», Lynx.Result.ofExcept_ok,
        Lynx.Result.pure_eq_ok, Int.sub_self, ctx4_dec_zero, divT, qsign, hs]


theorem min_int (x y : Int) :
    Erlang.erlang.«min/2» (.integer x) (.integer y) = .ok (.integer (min x y)) := by
  simp only [Erlang.erlang.«min/2», Term.compare_integers, Int.isLE_compare]
  by_cases h : x ≤ y
  · simp [h, Int.min_def]
  · simp [h, Int.min_def]

theorem exact_rem_eq (d : Dispatcher) (s1 s2 s : Int) (c1 c2 : Nat) (q : Int) (F : Term) :
    «exact_rem/4» d (newT s1 c1) (newT s2 c2) (dec s q 0) F =
      «context/4» d (dec s1 (c1 - c2 * q) 0) .nil (.atom "false") F := by
  rw [«exact_rem/4»]
  dl_maps
  unfold «add_align/4»
  simp only [Erlang.erlang.«*/2_integers», Erlang.erlang.«==/2_integers», ↓reduceIte, Term.«true», guard_tt,
    Lynx.Except.pure_eq_ok, Lynx.Result.ofExcept_ok, rbind_ok, Erlang.erlang.«-/2_integers», min_int,
    Int.min_self, Lynx.Result.pure_eq_ok]

/-- What `rem/2` returns. -/
abbrev remT (s1 : Int) (c1 c2 : Nat) : Term :=
  if c1 < c2 then newT s1 c1 else dec s1 ((c1 % c2 : Nat) : Int) 0

theorem rem_run (n : Nat) (s1 s2 : Int) (c1 c2 : Nat) (h2 : 0 < c2) (h1 : (c1 : Int) < 10 ^ 34)
    (h2' : (c2 : Int) < 10 ^ 34) {α : Type} (k : Term → Result α) (env : Environment)
    (ch : List ScheduleChoice) (hg : Good env) :
    ((«rem/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) >>= k).run
      env ch) = (k (remT s1 c1 c2)).run env ch := by
  obtain ⟨f, hg⟩ := hg
  have hd : Dispatcher.ofTable Erlang.program.fun_table (n + 1) =
      Dispatcher.step Erlang.program.fun_table (some (Dispatcher.ofTable Erlang.program.fun_table n)) := rfl
  have hr : (c1 : Int) - c2 * ((c1 : Int) / c2) = ((c1 % c2 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.emod_def]
  have hr' : ((c1 % c2 : Nat) : Int) < 10 ^ 34 := by
    have := Nat.mod_lt c1 h2; omega
  rw [hd, «rem/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  split
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    simp only [Erlang.erlang.«==/2_integers», Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc]
    by_cases hs : s1 = s2 <;>
      simp only [hs, ↓reduceIte, Term.«true», Term.«false», Lynx.Result.pure_eq_ok, rbind_ok, bind_assoc,
        ctx_get_bind, Result.get_continuation_apply, hg] <;>
      dl_maps <;>
      simp only [Lynx.Result.pure_eq_ok, rbind_ok, intdiv_spec _ c1 c2 h2 h1 h2', Lynx.Result.ofExcept_ok] <;>
      by_cases lt : c1 < c2 <;>
      simp only [lt, ↓reduceIte, rbind_ok, Lynx.Result.ofExcept_ok, Lynx.Result.pure_eq_ok, remT,
        ctx4_new _ _ _ _ h1, exact_rem_eq, hr, ctx4_dec _ _ _ _ hr']

theorem div_rem_run (n : Nat) (s1 s2 : Int) (c1 c2 : Nat) (h2 : 0 < c2) (h1 : (c1 : Int) < 10 ^ 34)
    (h2' : (c2 : Int) < 10 ^ 34) {α : Type} (k : Term → Result α) (env : Environment)
    (ch : List ScheduleChoice) (hg : Good env) :
    ((«div_rem/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) >>= k).run
      env ch) = (k (.tuple #[divT s1 s2 c1 c2, remT s1 c1 c2])).run env ch := by
  obtain ⟨f, hg⟩ := hg
  have hd : Dispatcher.ofTable Erlang.program.fun_table (n + 1) =
      Dispatcher.step Erlang.program.fun_table (some (Dispatcher.ofTable Erlang.program.fun_table n)) := rfl
  have hr : (c1 : Int) - c2 * ((c1 : Int) / c2) = ((c1 % c2 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.emod_def]
  have hr' : ((c1 % c2 : Nat) : Int) < 10 ^ 34 := by
    have := Nat.mod_lt c1 h2; omega
  rw [hd, «div_rem/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  split
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    simp only [Erlang.erlang.«==/2_integers», Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc]
    by_cases hs : s1 = s2 <;>
      simp only [hs, ↓reduceIte, Term.«true», Term.«false», Lynx.Result.pure_eq_ok, rbind_ok, bind_assoc,
        ctx_get_bind, Result.get_continuation_apply, hg] <;>
      dl_maps <;>
      simp only [Lynx.Result.pure_eq_ok, rbind_ok, intdiv_spec _ c1 c2 h2 h1 h2', Lynx.Result.ofExcept_ok] <;>
      by_cases lt : c1 < c2 <;>
      simp only [lt, ↓reduceIte, rbind_ok, bind_assoc, Erlang.erlang.«-/2_integers», Lynx.Result.ofExcept_ok,
        Lynx.Result.pure_eq_ok, Int.sub_self, ctx4_dec_zero, divT, qsign, hs, remT, exact_rem_eq, hr,
        ctx4_dec _ _ _ _ hr']

end DecimalLaws
