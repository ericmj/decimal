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

theorem getMapKeys_map (keys : List Term) (entries : List (Term × Term)) :
    Term.getMapKeys keys (.map entries) =
      (keys.mapM fun key =>
        (entries.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).map Prod.snd).getD [] :=
  rfl

/-- `dl_maps` that reads the default context with the `ctx_keys` lemmas. It
unfolds lookups only in map literals, so a lookup in a variable, such as the
context before `ctx_get_bind` replaces it with `ctxF`, stays for those lemmas. -/
macro "ctx_maps" : tactic => `(tactic| simp only [getMapKeys_map, List.mapM_cons, List.mapM_nil,
  List.find?_cons, Term.equalExact_eq_decide, Term.compareExact_atoms, Std.LawfulEqOrd.compare_eq_iff_eq,
  String.reduceEq, decide_true, decide_false, Option.map_some, Option.bind_some, Option.getD_some,
  Option.pure_def, Option.bind_eq_bind, List.find?_nil, Option.map_none, Option.bind_none, Option.getD_none,
  ctx_keys_struct, ctx_keys_precision, ctx_keys_rounding, ctx_keys_emax, ctx_keys_emin, ctx_keys_flags,
  ctx_keys_etiny, ctx_keys_emax_emin, ctx_keys_struct_rounding])

macro "ctx4_zero" : tactic => `(tactic| (
  rw [«context/4»]
  ctx_maps
  rw [«context/5»]
  ctx_maps
  split
  · rename_i h; simp at h
  rw [«exponent_limits/5»]
  ctx_maps
  try simp only [Int.natCast_zero]
  simp only [isMember_int_special, guard_false, Lynx.Except.ok_bind, «etiny/1», ne_int_atom,
    Lynx.Except.andAlso_true, Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers»]
  simp only [Int.reduceLT, ↓reduceIte, Term.«false»]
  rfl))

macro "ctx4_pos" c:ident hc:ident : tactic => `(tactic| (
  have := ndig_le_of_lt $c:ident 34 (by omega) (by exact_mod_cast $hc:ident)
  have := ndig_pos $c:ident
  rw [«context/4»]
  ctx_maps
  rw [«context/5»]
  ctx_maps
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

/-- The exponent limits keep a nonzero quotient below `10 ^ 34` with exponent zero, raising no signals. -/
theorem exponent_limits_int (s : Int) (c : Nat) (F : Term) (c0 : c ≠ 0) (hc : (c : Int) < 10 ^ 34) :
    «exponent_limits/5» (dec s c 0) (.integer (ndig c)) (ctxF F) (dec s c 0) (.atom "false") =
      .ok (.tuple #[dec s c 0, atoms []]) := by
  have := ndig_le_of_lt c 34 (by omega) (by exact_mod_cast hc)
  have := ndig_pos c
  rw [«exponent_limits/5»]
  simp only [dec_keys_coef, isMember_int_special, Lynx.Except.guard_ok, dec_keys3, Term.atom.injEq,
    String.reduceEq, imp_self, reduceCtorEq]
  have c0' : (c : Int) ≠ 0 := by omega
  simp only [dec_keys_struct_exp, ctx_keys_struct,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, ctx_keys_emax,
    ctx_keys_emin, Lynx.Except.pure_eq_ok, above_emax_int, guard_bool_ne, below_emin_int, cmp_eq, cmp_lt]
  have n1 : ¬ (6144 : Int) < (ndig c : Int) - 1 := by omega
  have n2 : ¬ (ndig c : Int) - 1 < (-6143 : Int) := by omega
  have n3 : ¬ (ndig c : Int) - 1 = (-6143 : Int) := by omega
  split
  · rename_i heq; simp at heq; omega
  · simp [n1, n2, n3, boolT, atoms]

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
