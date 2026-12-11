module

public import Lynx
public import Elixir.Decimal
public import Erlang.program
public import DecimalLaws.Context1
public import DecimalLaws.Rounded
public import DecimalLaws.RoundedPure

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`negate/1` of a finite decimal with a nonzero coefficient flips its sign and
calls `context/1` on it (`negate_code`), which returns a representable value as
is (`negate_writes`). The sign `negate/1` gives a zero depends on the context's
rounding, so these lemmas leave zero out. Rounding reads only the coefficient
and the exponent, so `rnd` keeps the sign it is given and rounds the same for
either sign (`rnd_fst`, `rnd_snd`), and it keeps a nonzero coefficient nonzero
(`rnd_ne_zero`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem update_sign_dec (s c e s' : Int) :
    Erlang.maps.«update/3» (.atom "sign") (.integer s') (dec s c e) = .ok (dec s' c e) := by
  simp [Erlang.maps.«update/3», Term.mapPut, dec]

theorem negate_code (n : Nat) (s c e : Int) (nz : c ≠ 0) :
    «negate/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s c e) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table n) (dec (-s) c e) := by
  rw [ofTable_succ, «negate/1».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«-/1_integer», Result.ofExcept_ok, rok_bind, is_map_dec, Result.guard_eq,
    Result.tryWith_ok, update_sign_dec, Term.true]
  split
  · simp_all
  · rfl

theorem negate_writes (n : Nat) (s : Int) (c : Nat) (e : Int) (nz : c ≠ 0) (lt : c < 10 ^ 34) (lo : -6176 ≤ e)
    (hi : e ≤ 6111) :
    Writes («negate/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (dec s c e)) (dec (-s) c e) := by
  rw [negate_code n s c e (by omega)]
  exact context1_rep _ _ _ _ lt lo hi

theorem rnd_fst (s : Int) (c : Nat) (e : Int) : (rnd s c e).1 = s := by
  unfold rnd rndAt
  by_cases big : 34 < ndig c
  · rw [ite_t big]
    by_cases top : rq c (ndig c - 34) = 10 ^ 34
    · rw [ite_t top]
    · rw [ite_f top]
  · rw [ite_f big]

theorem rnd_snd (s s' : Int) (c : Nat) (e : Int) : (rnd s c e).2 = (rnd s' c e).2 := by
  unfold rnd rndAt
  by_cases big : 34 < ndig c
  · rw [ite_t big, ite_t big]
    by_cases top : rq c (ndig c - 34) = 10 ^ 34
    · rw [ite_t top, ite_t top]
    · rw [ite_f top, ite_f top]
  · rw [ite_f big, ite_f big]

theorem rnd_ne_zero (s : Int) (c : Nat) (e : Int) (nz : c ≠ 0) : (rnd s c e).2.1 ≠ 0 := by
  by_cases big : 34 < ndig c
  · exact (rnd_big s c e big).2.1
  · unfold rnd
    rw [ite_f big]
    exact nz

end DecimalLaws
