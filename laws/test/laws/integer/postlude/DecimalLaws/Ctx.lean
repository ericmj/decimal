module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Basic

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

/-- The default context with the flags `f`. -/
abbrev ctxT (f : Term) : Term :=
  .map [(.atom "flags", f), (.atom "precision", .integer 34),
    (.atom "__struct__", .atom "Elixir.Decimal.Context"), (.atom "rounding", .atom "half_up"),
    (.atom "emax", .integer 6144), (.atom "emin", .integer (-6143)),
    (.atom "traps", .cons (.atom "invalid_operation") (.cons (.atom "division_by_zero") .nil))]

theorem etiny_spec (f : Term) : «etiny/1» (ctxT f) = .ok (.integer (-6176)) := by
  rw [«etiny/1»]
  dl_maps
  rfl

theorem isMember_int_special (x : Int) :
    Term.isMember (.integer x) [.atom "NaN", .atom "inf"] = .atom "false" := rfl

theorem isMember_nil : Term.isMember (.atom "nil") [.atom "false", .atom "nil"] = .atom "true" := rfl

theorem int_ne_atom (x : Int) (a : String) :
    Erlang.erlang.«/=/2» (.integer x) (.atom a) = .ok (.atom "true") := by
  simp [Erlang.erlang.«/=/2»]

theorem not_f : Erlang.erlang.«not/1» (.atom "false") = .ok (.atom "true") := rfl

theorem randAlso_t (r : Result) (b : Bool) : Result.andAlso (.ok (.atom "true")) r b = r := rfl

theorem rguard_tt {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "true")) body next = body () := by
  simp

theorem rbind_ok {α β : Type} (v : α) (k : α → Result β) : (Result.ok v >>= k) = k v := rfl

macro "ctx4_zero" : tactic => `(tactic| (
  rw [«context/4»]
  dl_maps
  rw [«context/5»]
  dl_maps
  split
  · rename_i h; simp at h
  rw [«exponent_limits/5»]
  dl_maps
  try simp only [Int.natCast_zero]
  simp only [isMember_int_special, guard_ff, Lynx.Except.ok_bind, etiny_spec, int_ne_atom,
    Lynx.Except.andAlso_true, Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers»]
  simp only [Int.reduceLT, ↓reduceIte, Term.«false»]
  rfl))

macro "ctx4_pos" c:ident hc:ident : tactic => `(tactic| (
  have := nd_le_34 $c:ident $hc:ident
  have := (nd_int $c:ident).1
  rw [«context/4»]
  dl_maps
  rw [«context/5»]
  dl_maps
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq; omega
  simp only [isMember_nil, rguard_tt, coef_length_spec, Lynx.Result.ofExcept_ok, rbind_ok,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«=</2_integers»,
    «above_emax?/2», «below_emin?/2», Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers»,
    Lynx.Result.pure_eq_ok]
  simp (disch := omega) only [ite_t, ite_f, Term.«true», Term.«false», not_f, randAlso_t,
    Lynx.Result.ofExcept_ok, rbind_ok]))

theorem ctx4_dec_zero (d : Dispatcher) (s : Int) (f : Term) :
    «context/4» d (dec s 0 0) .nil (.atom "false") (ctxT f) = .ok (dec s 0 0) := by
  ctx4_zero

theorem ctx4_dec_pos (d : Dispatcher) (s : Int) (c : Nat) (f : Term) (_c0 : c ≠ 0) (hc : (c : Int) < 10 ^ 34) :
    «context/4» d (dec s c 0) .nil (.atom "false") (ctxT f) = .ok (dec s c 0) := by
  ctx4_pos c hc

theorem ctx4_dec (d : Dispatcher) (s : Int) (c : Nat) (f : Term) (hc : (c : Int) < 10 ^ 34) :
    «context/4» d (dec s c 0) .nil (.atom "false") (ctxT f) = .ok (dec s c 0) := by
  by_cases c0 : c = 0
  · subst c0; exact ctx4_dec_zero d s f
  · exact ctx4_dec_pos d s c f c0 hc

theorem ctx4_new_zero (d : Dispatcher) (s : Int) (f : Term) :
    «context/4» d (newT s 0) .nil (.atom "false") (ctxT f) = .ok (newT s 0) := by
  ctx4_zero

theorem ctx4_new_pos (d : Dispatcher) (s : Int) (c : Nat) (f : Term) (_c0 : c ≠ 0) (hc : (c : Int) < 10 ^ 34) :
    «context/4» d (newT s c) .nil (.atom "false") (ctxT f) = .ok (newT s c) := by
  ctx4_pos c hc

theorem ctx4_new (d : Dispatcher) (s : Int) (c : Nat) (f : Term) (hc : (c : Int) < 10 ^ 34) :
    «context/4» d (newT s c) .nil (.atom "false") (ctxT f) = .ok (newT s c) := by
  by_cases c0 : c = 0
  · subst c0; exact ctx4_new_zero d s f
  · exact ctx4_new_pos d s c f c0 hc

end DecimalLaws
