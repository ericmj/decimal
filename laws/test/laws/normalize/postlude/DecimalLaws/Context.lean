module

public import Lynx
public import DecimalLaws.Digits
public import DecimalLaws.Code
public import Elixir.Decimal.NormalizeLawsTest
public import Elixir.DecimalLaws
public import Erlang.program

@[expose] public section

open Lynx

/-!
`context/5` on a decimal whose coefficient has at most 34 digits and whose
exponent is at least etiny (-6176), in the default context with no flags or
with only `subnormal` set. The value is never rounded or clamped: an adjusted
exponent in [emin, emax] takes the fast path, and one below emin goes through
`subnormal/3` with nothing to drop, which signals `subnormal`. With the
`subnormal` flag already set the result is pure; without it, the flag is
written to the process dictionary with `Decimal.Context.set/1`.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- A finite decimal struct as the laws build it. -/
abbrev dec (s : Int) (c : Nat) (e : Int) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "sign", .integer s),
    (.atom "coef", .integer c), (.atom "exp", .integer e)]

/-- The default context, `%Decimal.Context{}`, with the given flags. -/
abbrev ctx (flags : Term) : Term :=
  .map [(.atom "flags", flags), (.atom "precision", .integer 34),
    (.atom "__struct__", .atom "Elixir.Decimal.Context"), (.atom "rounding", .atom "half_up"),
    (.atom "emax", .integer 6144), (.atom "emin", .integer (-6143)),
    (.atom "traps", .list [.atom "invalid_operation", .atom "division_by_zero"])]

macro "dl_maps" : tactic => `(tactic| simp -failIfUnchanged only [Term.getMapKeys, List.mapM_cons, List.mapM_nil,
    List.find?_cons, List.find?_nil, Term.equalExact_eq_decide, Term.compareExact_atoms,
    Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_true, decide_false, Option.map_some,
    Option.map_none, Option.bind_some, Option.getD_some, Option.getD_none, pure, Except.pure,
    bind, Except.bind, Option.pure_def, Option.bind_eq_bind, Bool.cond_true, Bool.cond_false, Bool.false_eq_true,
    reduceCtorEq, ite_true, ite_false])

theorem ne_atoms (a b : String) :
    Erlang.erlang.«/=/2» (.atom a) (.atom b) = .ok (if a = b then Term.false else Term.true) := by
  simp [Erlang.erlang.«/=/2», Term.equal_eq_decide]

theorem eq_atoms (a b : String) :
    Erlang.erlang.«==/2» (.atom a) (.atom b) = .ok (if a = b then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide]

syntax "dl_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| dl_simp) => `(tactic| dl_simp [])
  | `(tactic| dl_simp [$hs,*]) => `(tactic| simp only [guard_true, guard_false, Except.andAlso_true,
      Except.andAlso_false, Except.orElse_true, Except.orElse_false, Term.true, Term.false, ite_true, ite_false,
      String.reduceEq, Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers»,
      Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», Erlang.erlang.«+/2_integers»,
      Erlang.erlang.«-/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«/=/2_integers»,
      Erlang.erlang.«not/1», ne_atoms, eq_atoms, Except.ok_bind, Except.pure_eq_ok, $hs,*])

theorem rok_bind {α β : Type} (v : α) (f : α → Result β) : (Result.ok v).bind f = f v := id rfl

theorem rbind_assoc {α β γ : Type} (a : Result α) (f : α → Result β) (g : β → Result γ) :
    (a.bind f).bind g = a.bind (fun x => (f x).bind g) :=
  bind_assoc (m := @Result) a f g

theorem rguard_true {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "true")) body next = body () := id rfl

theorem rguard_false {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "false")) body next = next () := id rfl

theorem randAlso_true (right : Result) (b : Bool) :
    Result.andAlso (.ok (.atom "true")) right b = right := id rfl

theorem rofExcept_ok {α : Type} (v : α) : Result.ofExcept (.ok v) = Result.ok v := id rfl

theorem isMember_nil_atoms : Term.isMember (.atom "nil") [.atom "false", .atom "nil"] = .atom "true" := by
  simp [Term.isMember_cons, Term.compareExact_atoms]

theorem isMember_int_atoms (n : Int) : Term.isMember (.integer n) [.atom "false", .atom "nil"] = .atom "false" := by
  simp [Term.isMember_cons]

theorem context5_fast (disp : Dispatcher) (fl : Term) (s : Int) (c : Nat) (e : Int)
    (pos : 0 < c) (lt : c < 10 ^ 34) (lo : -6143 ≤ e + ndigits c - 1) (hi : e + ndigits c - 1 ≤ 6144) :
    «context/5» disp (dec s c e) .nil (.atom "false") (ctx fl) (.atom "nil") = .ok (dec s c e) := by
  have ad := ndigits_le_of_lt c 34 (by omega) lt
  unfold «context/5»
  dl_maps
  split
  · rename_i h; simp at h
  simp only [rok_bind, rguard_true, rofExcept_ok,
    isMember_nil_atoms, coef_length_code c pos lt, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«=</2_integers», «above_emax?/2», «below_emin?/2»]
  split
  · rename_i h; simp at h; omega
  have h34 : (ndigits c : Int) ≤ 34 := by omega
  have hmax : ¬ ((6144 : Int) < e + ndigits c - 1) := by omega
  have hmin : ¬ (e + ndigits c - 1 < (-6143 : Int)) := by omega
  simp only [rok_bind, randAlso_true, rofExcept_ok, Erlang.erlang.«>/2_integers»,
    Erlang.erlang.«</2_integers», h34, hmax, hmin, ite_true, ite_false, Term.true, Term.false,
    Erlang.erlang.«not/1»]

theorem isMember_int_atoms2 (n : Int) (a b : String) :
    Term.isMember (.integer n) [.atom a, .atom b] = .atom "false" := by
  simp [Term.isMember_cons]

theorem max_ints (a b : Int) :
    Erlang.erlang.«max/2» (.integer a) (.integer b) = .ok (.integer (if b ≤ a then a else b)) := by
  simp [Erlang.erlang.«max/2», Int.isGE_compare]
  split <;> rfl

theorem etiny_ctx (fl : Term) : «etiny/1» (ctx fl) = .ok (.integer (-6176)) := by
  unfold «etiny/1»
  dl_maps
  rfl

theorem precision5_small (s : Int) (c : Nat) (e : Int) (d : Int) (h : d ≤ 34) :
    «precision/5» (dec s c e) (.integer d) (.integer 34) (.atom "half_up") (.atom "false") =
      .ok (.tuple #[dec s c e, .nil, .integer d]) := by
  unfold «precision/5»
  dl_maps
  have h' : ¬ (34 : Int) < d := by omega
  dl_simp [isMember_int_atoms, isMember_int_atoms2, h']
  done

theorem subnormal3_exact (s : Int) (c : Nat) (e : Int) (fl : Term) (lo : -6176 ≤ e) :
    «subnormal/3» (dec s c e) (.atom "false") (ctx fl) =
      .ok (.tuple #[dec s c e, .list [.atom "subnormal"]]) := by
  unfold «subnormal/3»
  dl_maps
  have h : (if 0 ≤ -6176 - e then -6176 - e else 0) = 0 := by split <;> omega
  rw [etiny_ctx]
  dl_simp [max_ints, h]
  done

theorem exponent_limits_sub (s : Int) (c : Nat) (e : Int) (fl : Term) (d : Int)
    (pos : 0 < c) (lo : -6176 ≤ e) (below : e + d - 1 < -6143) :
    «exponent_limits/5» (dec s c e) (.integer d) (ctx fl) (dec s c e) (.atom "false") =
      .ok (.tuple #[dec s c e, .list [.atom "subnormal"]]) := by
  unfold «exponent_limits/5»
  dl_maps
  dl_simp [isMember_int_atoms2]
  split
  · rename_i h; simp at h; omega
  have hmax : ¬ ((6144 : Int) < e + d - 1) := by omega
  dl_simp [«above_emax?/2», «below_emin?/2», hmax, below]
  rw [subnormal3_exact s c e fl lo]
  done

theorem merge_sub : «merge_signals/3» .nil .nil (.list [.atom "subnormal"]) =
    .ok (.list [.atom "subnormal"]) := by
  rfl

theorem record_nil : «record_signals/4» (.list [.atom "subnormal"]) .nil
    (.list [.atom "invalid_operation", .atom "division_by_zero"]) (.atom "nil") =
    .ok (.tuple #[.list [.atom "subnormal"], .atom "nil"]) := by
  rfl

theorem record_sub : «record_signals/4» (.list [.atom "subnormal"]) (.list [.atom "subnormal"])
    (.list [.atom "invalid_operation", .atom "division_by_zero"]) (.atom "nil") =
    .ok (.tuple #[.list [.atom "subnormal"], .atom "nil"]) := by
  rfl

theorem isMember_ctx (fl : Term) : Term.isMember (ctx fl) [.atom "false", .atom "nil"] = .atom "false" := by
  simp [Term.isMember_cons]

theorem ne_sub_sub : Erlang.erlang.«=/=/2» (.list [.atom "subnormal"]) (.list [.atom "subnormal"]) =
    .ok (.atom "false") := rfl

theorem ne_sub_nil : Erlang.erlang.«=/=/2» (.list [.atom "subnormal"]) .nil = .ok (.atom "true") := rfl

theorem is_map_ctx (fl : Term) : Erlang.erlang.«is_map/1» (ctx fl) = .ok (.atom "true") := rfl

theorem update_ctx0 : Erlang.maps.«update/3» (.atom "flags") (.list [.atom "subnormal"]) (ctx .nil) =
    .ok (ctx (.list [.atom "subnormal"])) := rfl

theorem handle_error_ctx1 (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    «handle_error/4» disp (.list [.atom "subnormal"]) (.atom "nil") (dec s c e) (ctx (.list [.atom "subnormal"])) =
      .ok (.tuple #[.atom "ok", dec s c e]) := by
  unfold «handle_error/4» «do_handle_error/4»
  rw [isMember_ctx]
  dl_maps
  simp only [rok_bind, rguard_true, rguard_false, rofExcept_ok, Erlang.erlang.«is_list/1»,
    Term.true]
  dl_maps
  rw [record_sub]
  dl_maps
  simp only [rok_bind, rofExcept_ok]
  rw [ne_sub_sub]
  simp only [rok_bind, rofExcept_ok]

theorem handle_error_ctx0 (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    «handle_error/4» disp (.list [.atom "subnormal"]) (.atom "nil") (dec s c e) (ctx .nil) =
      (Elixir.Decimal.Context.«set/1» disp (ctx (.list [.atom "subnormal"]))).bind
        (fun _ => .ok (.tuple #[.atom "ok", dec s c e])) := by
  unfold «handle_error/4» «do_handle_error/4»
  rw [isMember_ctx]
  dl_maps
  simp only [rok_bind, rguard_true, rguard_false, rofExcept_ok, Erlang.erlang.«is_list/1»,
    Term.true]
  dl_maps
  rw [record_nil]
  dl_maps
  simp only [rok_bind, rofExcept_ok]
  rw [ne_sub_nil, is_map_ctx, update_ctx0]
  simp only [rok_bind, rofExcept_ok, rguard_true]
  done

theorem context5_sub1 (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (pos : 0 < c) (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (below : e + ndigits c - 1 < -6143) :
    «context/5» disp (dec s c e) .nil (.atom "false") (ctx (.list [.atom "subnormal"])) (.atom "nil") =
      .ok (dec s c e) := by
  have ad := ndigits_le_of_lt c 34 (by omega) lt
  unfold «context/5»
  dl_maps
  split
  · rename_i h; simp at h
  simp only [rok_bind, rguard_true, rofExcept_ok,
    isMember_nil_atoms, coef_length_code c pos lt, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«=</2_integers», «above_emax?/2», «below_emin?/2»]
  split
  · rename_i h; simp at h; omega
  have h34 : (ndigits c : Int) ≤ 34 := by omega
  have hmax : ¬ ((6144 : Int) < e + ndigits c - 1) := by omega
  simp only [rok_bind, randAlso_true, rofExcept_ok, Erlang.erlang.«>/2_integers»,
    Erlang.erlang.«</2_integers», h34, hmax, below, ite_true, ite_false, Term.true, Term.false,
    Erlang.erlang.«not/1»]
  rw [precision5_small s c e _ h34]
  simp only [rok_bind, rofExcept_ok]
  rw [exponent_limits_sub s c e _ _ pos lo below]
  simp only [rok_bind, rofExcept_ok]
  rw [merge_sub]
  simp only [rok_bind, rofExcept_ok]
  rw [handle_error_ctx1]
  simp only [rok_bind]

theorem context5_sub0 (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (pos : 0 < c) (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (below : e + ndigits c - 1 < -6143) :
    «context/5» disp (dec s c e) .nil (.atom "false") (ctx .nil) (.atom "nil") =
      (Elixir.Decimal.Context.«set/1» disp (ctx (.list [.atom "subnormal"]))).bind
        (fun _ => .ok (dec s c e)) := by
  have ad := ndigits_le_of_lt c 34 (by omega) lt
  unfold «context/5»
  dl_maps
  split
  · rename_i h; simp at h
  simp only [rok_bind, rguard_true, rofExcept_ok,
    isMember_nil_atoms, coef_length_code c pos lt, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«=</2_integers», «above_emax?/2», «below_emin?/2»]
  split
  · rename_i h; simp at h; omega
  have h34 : (ndigits c : Int) ≤ 34 := by omega
  have hmax : ¬ ((6144 : Int) < e + ndigits c - 1) := by omega
  simp only [rok_bind, randAlso_true, rofExcept_ok, Erlang.erlang.«>/2_integers»,
    Erlang.erlang.«</2_integers», h34, hmax, below, ite_true, ite_false, Term.true, Term.false,
    Erlang.erlang.«not/1»]
  rw [precision5_small s c e _ h34]
  simp only [rok_bind, rofExcept_ok]
  rw [exponent_limits_sub s c e _ _ pos lo below]
  simp only [rok_bind, rofExcept_ok]
  rw [merge_sub]
  simp only [rok_bind, rofExcept_ok]
  rw [handle_error_ctx0]
  simp only [rbind_assoc, rok_bind]

theorem ne_int_infinity (n : Int) : Erlang.erlang.«/=/2» (.integer n) (.atom "infinity") =
    .ok (.atom "true") := rfl

theorem exponent_limits_zero (s e : Int) (fl : Term) (lo : -6176 ≤ e) (hi : e ≤ 6144) :
    «exponent_limits/5» (dec s 0 e) (.integer 1) (ctx fl) (dec s 0 e) (.atom "false") =
      .ok (.tuple #[dec s 0 e, .nil]) := by
  have h1 : ¬ (6144 : Int) < e := by omega
  have h2 : ¬ e < (-6176 : Int) := by omega
  unfold «exponent_limits/5»
  dl_maps
  rw [etiny_ctx]
  dl_simp [isMember_int_atoms2, ne_int_infinity, Int.natCast_zero, h1, h2]
  done

theorem handle_error_nil (disp : Dispatcher) (r cx : Term) :
    «handle_error/4» disp .nil (.atom "nil") r cx = .ok (.tuple #[.atom "ok", r]) := by
  unfold «handle_error/4»
  rfl

/-- A zero takes the clause of `context/5` that only applies the exponent
limits, which leave an exponent between etiny and emax as it is. -/
theorem context5_zero (disp : Dispatcher) (fl : Term) (s e : Int) (lo : -6176 ≤ e) (hi : e ≤ 6144) :
    «context/5» disp (dec s 0 e) .nil (.atom "false") (ctx fl) (.atom "nil") = .ok (dec s 0 e) := by
  unfold «context/5»
  dl_maps
  split
  · rename_i h; simp at h
  simp only [Int.natCast_zero]
  rw [exponent_limits_zero s e fl lo hi]
  simp only [rok_bind, rofExcept_ok]
  rw [show «merge_signals/3» .nil .nil .nil = .ok .nil from rfl]
  simp only [rok_bind, rofExcept_ok]
  rw [handle_error_nil]
  simp only [rok_bind]

end DecimalLaws
