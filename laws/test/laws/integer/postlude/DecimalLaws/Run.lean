module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Context4
public import DecimalLaws.Division
public import Erlang.program

@[expose] public section

set_option linter.unusedSimpArgs false

open Lynx

/-!
`Decimal.div_int/2`, `rem/2` and `div_rem/2` on the structs `new/1` builds from
integers below `10 ^ 34` in magnitude, with a nonzero divisor. Each reads the
context from the process dictionary once, which holds the default context with
some flags (`GoodEnv`), and returns without writing it: the quotient comes from
`integer_division/6` (`intdiv_spec`), and `context/4` returns the zero quotient
and the remainder as they are (`ctx4_dec`, `ctx4_new`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The sign of a quotient. -/
abbrev qsign (s1 s2 : Int) : Int := if s1 = s2 then 1 else -1

/-- What `div_int/2` returns. -/
abbrev divT (s1 s2 : Int) (c1 c2 : Nat) : Term :=
  if c1 < c2 then dec (qsign s1 s2) 0 0 else dec (qsign s1 s2) ((c1 : Int) / c2) 0

theorem div_int_run (n : Nat) (s1 s2 : Int) (c1 c2 : Nat) (h2 : 0 < c2) (h1 : (c1 : Int) < 10 ^ 34)
    (h2' : (c2 : Int) < 10 ^ 34) {α : Type} (k : Term → Result α) (env : Environment)
    (ch : List ScheduleChoice) (hg : GoodEnv env) :
    ((«div_int/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) >>= k).run
      env ch) = (k (divT s1 s2 c1 c2)).run env ch := by
  obtain ⟨f, hg⟩ := hg
  rw [ofTable_succ, «div_int/2».eq_def]
  dsimp only [Dispatcher.step]
  ctx_maps
  split
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    simp only [Erlang.erlang.«==/2_integers», Lynx.Result.ofExcept_ok, rok_bind, bind_assoc]
    by_cases hs : s1 = s2 <;>
      simp only [hs, ↓reduceIte, Term.«true», Term.«false», Lynx.Result.pure_eq_ok, rok_bind, bind_assoc,
        ctx_get_bind, Result.get_continuation_apply, hg] <;>
      ctx_maps <;>
      simp only [Lynx.Result.pure_eq_ok, rok_bind, intdiv_spec _ c1 c2 h2 h1 h2', Lynx.Result.ofExcept_ok] <;>
      by_cases lt : c1 < c2 <;>
      simp only [lt, ↓reduceIte, rok_bind, Erlang.erlang.«-/2_integers», Lynx.Result.ofExcept_ok,
        Lynx.Result.pure_eq_ok, Int.sub_self, divT, qsign, hs] <;>
      erw [ctx4_dec_zero] <;> rfl


theorem exact_rem_eq (d : Dispatcher) (s1 s2 s : Int) (c1 c2 : Nat) (q : Int) (F : Term) :
    «exact_rem/4» d (newT s1 c1) (newT s2 c2) (dec s q 0) F =
      «context/4» d (dec s1 (c1 - c2 * q) 0) .nil (.atom "false") F := by
  rw [«exact_rem/4»]
  dl_maps
  unfold «add_align/4»
  simp only [Erlang.erlang.«*/2_integers», Erlang.erlang.«==/2_integers», ↓reduceIte, Term.«true», guard_true,
    Lynx.Except.pure_eq_ok, Lynx.Result.ofExcept_ok, rok_bind, Erlang.erlang.«-/2_integers», min_int,
    Int.min_self, Lynx.Result.pure_eq_ok]

theorem zero_quotient_rem_eq (d : Dispatcher) (s1 s2 : Int) (c1 c2 : Nat) (F : Term) :
    «zero_quotient_rem/3» d (newT s1 c1) (newT s2 c2) F = «context/4» d (newT s1 c1) .nil (.atom "false") F := by
  rw [«zero_quotient_rem/3»]
  dl_maps
  simp [cmp_gt]

/-- What `rem/2` returns. -/
abbrev remT (s1 : Int) (c1 c2 : Nat) : Term :=
  if c1 < c2 then newT s1 c1 else dec s1 ((c1 % c2 : Nat) : Int) 0

theorem rem_run (n : Nat) (s1 s2 : Int) (c1 c2 : Nat) (h2 : 0 < c2) (h1 : (c1 : Int) < 10 ^ 34)
    (h2' : (c2 : Int) < 10 ^ 34) {α : Type} (k : Term → Result α) (env : Environment)
    (ch : List ScheduleChoice) (hg : GoodEnv env) :
    ((«rem/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) >>= k).run
      env ch) = (k (remT s1 c1 c2)).run env ch := by
  obtain ⟨f, hg⟩ := hg
  have hr : (c1 : Int) - c2 * ((c1 : Int) / c2) = ((c1 % c2 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.emod_def]
  have hr' : ((c1 % c2 : Nat) : Int) < 10 ^ 34 := by
    have := Nat.mod_lt c1 h2; omega
  rw [ofTable_succ, «rem/2».eq_def]
  dsimp only [Dispatcher.step]
  ctx_maps
  split
  all_goals (try (rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    simp only [Erlang.erlang.«==/2_integers», Lynx.Result.ofExcept_ok, rok_bind, bind_assoc]
    by_cases hs : s1 = s2 <;>
      simp only [hs, ↓reduceIte, Term.«true», Term.«false», Lynx.Result.pure_eq_ok, rok_bind, bind_assoc,
        ctx_get_bind, Result.get_continuation_apply, hg] <;>
      ctx_maps <;>
      simp only [Lynx.Result.pure_eq_ok, rok_bind, intdiv_spec _ c1 c2 h2 h1 h2', Lynx.Result.ofExcept_ok] <;>
      by_cases lt : c1 < c2 <;>
      simp only [lt, ↓reduceIte, rok_bind, Lynx.Result.ofExcept_ok, Lynx.Result.pure_eq_ok, remT,
        exact_rem_eq, zero_quotient_rem_eq, hr] <;>
      (first | erw [ctx4_new _ _ _ _ h1] | erw [ctx4_dec _ _ _ _ hr']) <;> rfl

theorem div_rem_run (n : Nat) (s1 s2 : Int) (c1 c2 : Nat) (h2 : 0 < c2) (h1 : (c1 : Int) < 10 ^ 34)
    (h2' : (c2 : Int) < 10 ^ 34) {α : Type} (k : Term → Result α) (env : Environment)
    (ch : List ScheduleChoice) (hg : GoodEnv env) :
    ((«div_rem/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) >>= k).run
      env ch) = (k (.tuple #[divT s1 s2 c1 c2, remT s1 c1 c2])).run env ch := by
  obtain ⟨f, hg⟩ := hg
  have hr : (c1 : Int) - c2 * ((c1 : Int) / c2) = ((c1 % c2 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.emod_def]
  have hr' : ((c1 % c2 : Nat) : Int) < 10 ^ 34 := by
    have := Nat.mod_lt c1 h2; omega
  rw [ofTable_succ, «div_rem/2».eq_def]
  dsimp only [Dispatcher.step]
  ctx_maps
  split
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals (try (split; · rename_i heq; simp at heq; omega))
  all_goals
    simp only [Erlang.erlang.«==/2_integers», Lynx.Result.ofExcept_ok, rok_bind, bind_assoc]
    by_cases hs : s1 = s2 <;>
      simp only [hs, ↓reduceIte, Term.«true», Term.«false», Lynx.Result.pure_eq_ok, rok_bind, bind_assoc,
        ctx_get_bind, Result.get_continuation_apply, hg] <;>
      ctx_maps <;>
      simp only [Lynx.Result.pure_eq_ok, rok_bind, intdiv_spec _ c1 c2 h2 h1 h2', Lynx.Result.ofExcept_ok] <;>
      by_cases lt : c1 < c2 <;>
      simp only [lt, ↓reduceIte, rok_bind, bind_assoc, Erlang.erlang.«-/2_integers», Lynx.Result.ofExcept_ok,
        Lynx.Result.pure_eq_ok, Int.sub_self, divT, qsign, hs, remT, exact_rem_eq, zero_quotient_rem_eq, hr] <;>
      (repeat (first | erw [ctx4_dec_zero] | erw [ctx4_dec _ _ _ _ hr'] | erw [ctx4_new _ _ _ _ h1] |
        simp only [rok_bind, bind_assoc]))

end DecimalLaws
