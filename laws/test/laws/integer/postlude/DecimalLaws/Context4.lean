module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Basic
public import DecimalLaws.Ctx5

@[expose] public section

set_option linter.unusedSimpArgs false

open Lynx

/-!
`Decimal.context/4` on the integer results of the division laws: a coefficient
below `10 ^ 34` with exponent zero is returned as it is, raising no signals, so
the process dictionary is left alone.
-/

namespace DecimalLaws

open Elixir.Decimal

macro "ctx4_zero" : tactic => `(tactic| (
  rw [«context/4»]
  dl_maps [ctxF]
  rw [«context/5»]
  dl_maps [ctxF]
  split
  · rename_i h; simp at h
  rw [«exponent_limits/5»]
  dl_maps [ctxF]
  try simp only [Int.natCast_zero]
  simp only [isMember_int_special, guard_false, Lynx.Except.ok_bind, «etiny/1», ne_int_atom,
    Lynx.Except.andAlso_true, Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers»]
  simp only [Int.reduceLT, ↓reduceIte, Term.«false»]
  rfl))

macro "ctx4_pos" c:ident hc:ident : tactic => `(tactic| (
  have := ndig_le_of_lt $c:ident 34 (by omega) (by exact_mod_cast $hc:ident)
  have := ndig_pos $c:ident
  rw [«context/4»]
  dl_maps [ctxF]
  rw [«context/5»]
  dl_maps [ctxF]
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq; omega
  simp only [isMember_nil_bool, rguard_true, coef_length_nat, Lynx.Result.ofExcept_ok, rok_bind,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«=</2_integers»,
    «above_emax?/2», «below_emin?/2», Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers»,
    Lynx.Result.pure_eq_ok]
  simp (disch := omega) only [ite_t, ite_f, Term.«true», Term.«false», Erlang.erlang.«not/1», rand_true,
    Lynx.Result.ofExcept_ok, rok_bind]))

theorem ctx4_dec_zero (d : Dispatcher) (s : Int) (f : Term) :
    «context/4» d (dec s 0 0) .nil (.atom "false") (ctxF f) = .ok (dec s 0 0) := by
  ctx4_zero

theorem ctx4_dec_pos (d : Dispatcher) (s : Int) (c : Nat) (f : Term) (_c0 : c ≠ 0) (hc : (c : Int) < 10 ^ 34) :
    «context/4» d (dec s c 0) .nil (.atom "false") (ctxF f) = .ok (dec s c 0) := by
  ctx4_pos c hc

theorem ctx4_dec (d : Dispatcher) (s : Int) (c : Nat) (f : Term) (hc : (c : Int) < 10 ^ 34) :
    «context/4» d (dec s c 0) .nil (.atom "false") (ctxF f) = .ok (dec s c 0) := by
  by_cases c0 : c = 0
  · subst c0; exact ctx4_dec_zero d s f
  · exact ctx4_dec_pos d s c f c0 hc

theorem ctx4_new_zero (d : Dispatcher) (s : Int) (f : Term) :
    «context/4» d (newT s 0) .nil (.atom "false") (ctxF f) = .ok (newT s 0) := by
  ctx4_zero

theorem ctx4_new_pos (d : Dispatcher) (s : Int) (c : Nat) (f : Term) (_c0 : c ≠ 0) (hc : (c : Int) < 10 ^ 34) :
    «context/4» d (newT s c) .nil (.atom "false") (ctxF f) = .ok (newT s c) := by
  ctx4_pos c hc

theorem ctx4_new (d : Dispatcher) (s : Int) (c : Nat) (f : Term) (hc : (c : Int) < 10 ^ 34) :
    «context/4» d (newT s c) .nil (.atom "false") (ctxF f) = .ok (newT s c) := by
  by_cases c0 : c = 0
  · subst c0; exact ctx4_new_zero d s f
  · exact ctx4_new_pos d s c f c0 hc

end DecimalLaws
