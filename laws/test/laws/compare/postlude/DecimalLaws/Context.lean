module

public import Lynx
public import DecimalLaws.Compare
public import Elixir.Decimal
public import Erlang.program

@[expose] public section

open Lynx

/-!
`Decimal.context/1` on a decimal128-representable value: a coefficient below
`10^34` and an exponent from etiny (-6176) to 6111, in the default context with
no flags or with only `subnormal` set (`Good`). The value is returned as is. A
zero and a value whose adjusted exponent is in [emin, emax] are pure; a value
below emin goes through `subnormal/3` with nothing to drop, which signals
`subnormal`. Without the flag it is written to the process dictionary with
`Decimal.Context.set/1`, which leaves the dictionary `Good`.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The default context, `%Decimal.Context{}`, with the given flags. -/
abbrev ctx (flags : Term) : Term :=
  .map [(.atom "flags", flags), (.atom "precision", .integer 34),
    (.atom "__struct__", .atom "Elixir.Decimal.Context"), (.atom "rounding", .atom "half_up"),
    (.atom "emax", .integer 6144), (.atom "emin", .integer (-6143)),
    (.atom "traps", .list [.atom "invalid_operation", .atom "division_by_zero"])]

/-- Look up the keys that clause patterns match in `dec` and `ctx` maps. -/
macro "cx_maps" : tactic => `(tactic| simp -failIfUnchanged only [Term.getMapKeys, List.mapM_cons,
    List.mapM_nil, List.find?_cons, List.find?_nil, Term.equalExact_eq_decide, Term.compareExact_atoms,
    Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_true, decide_false, Option.map_some,
    Option.map_none, Option.bind_some, Option.getD_some, Option.getD_none, pure, Except.pure,
    bind, Except.bind, Option.pure_def, Option.bind_eq_bind, Bool.cond_true, Bool.cond_false, Bool.false_eq_true,
    reduceCtorEq, ite_true, ite_false])

theorem ne_atoms (a b : String) :
    Erlang.erlang.«/=/2» (.atom a) (.atom b) = .ok (if a = b then Term.false else Term.true) := by
  simp [Erlang.erlang.«/=/2», Term.equal_eq_decide]

syntax "cx_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| cx_simp) => `(tactic| cx_simp [])
  | `(tactic| cx_simp [$hs,*]) => `(tactic| simp only [eguard_true, eguard_false, Except.andAlso_true,
      Except.andAlso_false, Except.orElse_true, Except.orElse_false, Term.true, Term.false, ite_true, ite_false,
      String.reduceEq, Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers»,
      Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», Erlang.erlang.«+/2_integers»,
      Erlang.erlang.«-/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«/=/2_integers»,
      Erlang.erlang.«not/1», ne_atoms, eq_atoms, Except.ok_bind, Except.pure_eq_ok, $hs,*])

theorem rok_bind {α β : Type} (v : α) (f : α → Result β) : (Result.ok v).bind f = f v := id rfl

theorem rbind_assoc {α β γ : Type} (a : Result α) (f : α → Result β) (g : β → Result γ) :
    (a.bind f).bind g = a.bind (fun x => (f x).bind g) :=
  bind_assoc (m := @Result) a f g

theorem rofExcept_ok {α : Type} (v : α) : Result.ofExcept (.ok v) = Result.ok v := id rfl

theorem isMember_nil_atoms : Term.isMember (.atom "nil") [.atom "false", .atom "nil"] = .atom "true" := by
  simp [Term.isMember_cons, Term.compareExact_atoms]

theorem isMember_int_atoms (n : Int) : Term.isMember (.integer n) [.atom "false", .atom "nil"] = .atom "false" := by
  simp [Term.isMember_cons]

theorem isMember_int_atoms2 (n : Int) (a b : String) :
    Term.isMember (.integer n) [.atom a, .atom b] = .atom "false" := by
  simp [Term.isMember_cons]

/-- A coefficient below `10^34` has at most 34 digits. -/
theorem digits_le_34 (c L : Nat) (d : DigitsOf c L) (lt : c < 10 ^ 34) : L ≤ 34 := by
  obtain ⟨h1, -⟩ := d
  have : 10 ^ (L - 1) < 10 ^ 34 := Nat.lt_of_le_of_lt h1 lt
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp this
  omega

theorem context5_fast (disp : Dispatcher) (fl : Term) (s : Int) (c L : Nat) (e : Int)
    (hL : «coef_length/1» (.integer c) = .ok (.integer L)) (pos : 0 < c) (h34 : L ≤ 34)
    (lo : -6143 ≤ e + L - 1) (hi : e + L - 1 ≤ 6144) :
    «context/5» disp (dec s c e) .nil (.atom "false") (ctx fl) (.atom "nil") = .ok (dec s c e) := by
  unfold «context/5»
  cx_maps
  split
  · rename_i h; simp at h
  simp only [rok_bind, rguard_true, rofExcept_ok,
    isMember_nil_atoms, hL, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«=</2_integers», «above_emax?/2», «below_emin?/2»]
  split
  · rename_i h; simp at h; omega
  have h34' : (L : Int) ≤ 34 := by omega
  have hmax : ¬ ((6144 : Int) < e + L - 1) := by omega
  have hmin : ¬ (e + L - 1 < (-6143 : Int)) := by omega
  simp only [rok_bind, rand_true, rofExcept_ok, Erlang.erlang.«>/2_integers»,
    Erlang.erlang.«</2_integers», h34', hmax, hmin, ite_true, ite_false, Term.true, Term.false,
    Erlang.erlang.«not/1»]

theorem max_ints (a b : Int) :
    Erlang.erlang.«max/2» (.integer a) (.integer b) = .ok (.integer (if b ≤ a then a else b)) := by
  simp [Erlang.erlang.«max/2», Int.isGE_compare]
  split <;> rfl

theorem etiny_ctx (fl : Term) : «etiny/1» (ctx fl) = .ok (.integer (-6176)) := by
  unfold «etiny/1»
  cx_maps
  rfl

theorem precision5_small (s : Int) (c : Nat) (e : Int) (d : Int) (h : d ≤ 34) :
    «precision/5» (dec s c e) (.integer d) (.integer 34) (.atom "half_up") (.atom "false") =
      .ok (.tuple #[dec s c e, .nil, .integer d]) := by
  unfold «precision/5»
  cx_maps
  have h' : ¬ (34 : Int) < d := by omega
  cx_simp [isMember_int_atoms, isMember_int_atoms2, h']

theorem subnormal3_exact (s : Int) (c : Nat) (e : Int) (fl : Term) (lo : -6176 ≤ e) :
    «subnormal/3» (dec s c e) (.atom "false") (ctx fl) =
      .ok (.tuple #[dec s c e, .list [.atom "subnormal"]]) := by
  unfold «subnormal/3»
  cx_maps
  have h : (if 0 ≤ -6176 - e then -6176 - e else 0) = 0 := by split <;> omega
  rw [etiny_ctx]
  cx_simp [max_ints, h]

theorem exponent_limits_sub (s : Int) (c : Nat) (e : Int) (fl : Term) (d : Int)
    (pos : 0 < c) (lo : -6176 ≤ e) (below : e + d - 1 < -6143) :
    «exponent_limits/5» (dec s c e) (.integer d) (ctx fl) (dec s c e) (.atom "false") =
      .ok (.tuple #[dec s c e, .list [.atom "subnormal"]]) := by
  unfold «exponent_limits/5»
  cx_maps
  cx_simp [isMember_int_atoms2]
  split
  · rename_i h; simp at h; omega
  have hmax : ¬ ((6144 : Int) < e + d - 1) := by omega
  cx_simp [«above_emax?/2», «below_emin?/2», hmax, below]
  rw [subnormal3_exact s c e fl lo]

theorem int_ne_atom (x : Int) (a : String) :
    Erlang.erlang.«/=/2» (.integer x) (.atom a) = .ok (.atom "true") := by
  simp [Erlang.erlang.«/=/2»]

theorem exponent_limits_zero (s e : Int) (fl : Term) (lo : -6176 ≤ e) (hi : e ≤ 6144) :
    «exponent_limits/5» (dec s 0 e) (.integer 1) (ctx fl) (dec s 0 e) (.atom "false") =
      .ok (.tuple #[dec s 0 e, .nil]) := by
  unfold «exponent_limits/5»
  cx_maps
  cx_simp [isMember_int_atoms2]
  rw [etiny_ctx]
  have h1 : ¬ ((6144 : Int) < e) := by omega
  have h2 : ¬ (e < (-6176 : Int)) := by omega
  cx_simp [h1, h2, int_ne_atom]

theorem merge_sub : «merge_signals/3» .nil .nil (.list [.atom "subnormal"]) =
    .ok (.list [.atom "subnormal"]) := by
  rfl

theorem merge_nil : «merge_signals/3» .nil .nil .nil = .ok .nil := by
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

theorem handle_error_nil (disp : Dispatcher) (v c : Term) :
    «handle_error/4» disp .nil (.atom "nil") v c = .ok (.tuple #[.atom "ok", v]) := by
  unfold «handle_error/4»
  rfl

theorem handle_error_ctx1 (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    «handle_error/4» disp (.list [.atom "subnormal"]) (.atom "nil") (dec s c e) (ctx (.list [.atom "subnormal"])) =
      .ok (.tuple #[.atom "ok", dec s c e]) := by
  unfold «handle_error/4» «do_handle_error/4»
  rw [isMember_ctx]
  cx_maps
  simp only [rok_bind, rguard_true, rguard_false, rofExcept_ok, Erlang.erlang.«is_list/1»,
    Term.true]
  cx_maps
  rw [record_sub]
  cx_maps
  simp only [rok_bind, rofExcept_ok]
  rw [ne_sub_sub]
  simp only [rok_bind, rofExcept_ok]

theorem handle_error_ctx0 (disp : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    «handle_error/4» disp (.list [.atom "subnormal"]) (.atom "nil") (dec s c e) (ctx .nil) =
      (Elixir.Decimal.Context.«set/1» disp (ctx (.list [.atom "subnormal"]))).bind
        (fun _ => .ok (.tuple #[.atom "ok", dec s c e])) := by
  unfold «handle_error/4» «do_handle_error/4»
  rw [isMember_ctx]
  cx_maps
  simp only [rok_bind, rguard_true, rguard_false, rofExcept_ok, Erlang.erlang.«is_list/1»,
    Term.true]
  cx_maps
  rw [record_nil]
  cx_maps
  simp only [rok_bind, rofExcept_ok]
  rw [ne_sub_nil, is_map_ctx, update_ctx0]
  simp only [rok_bind, rofExcept_ok, rguard_true]

theorem context5_zero (disp : Dispatcher) (fl : Term) (s e : Int) (lo : -6176 ≤ e) (hi : e ≤ 6144) :
    «context/5» disp (dec s 0 e) .nil (.atom "false") (ctx fl) (.atom "nil") = .ok (dec s 0 e) := by
  unfold «context/5»
  cx_maps
  simp only [rok_bind, rofExcept_ok, exponent_limits_zero s e fl lo hi, merge_nil, handle_error_nil]
  split
  · rename_i h; simp at h
  · rfl

/-- The clauses of `context/5` a nonzero value below emin reaches, up to the
signal it hands `handle_error/4`. -/
theorem context5_sub (disp : Dispatcher) (fl : Term) (s : Int) (c L : Nat) (e : Int)
    (hL : «coef_length/1» (.integer c) = .ok (.integer L)) (pos : 0 < c) (h34 : L ≤ 34)
    (lo : -6176 ≤ e) (below : e + L - 1 < -6143) :
    «context/5» disp (dec s c e) .nil (.atom "false") (ctx fl) (.atom "nil") =
      («handle_error/4» disp (.list [.atom "subnormal"]) (.atom "nil") (dec s c e) (ctx fl)).bind
        (fun r => match r with
          | .tuple ⟨[.atom "ok", v]⟩ => .ok v
          | .tuple ⟨[.atom "error", v]⟩ => do
            let x ← Result.ofExcept (Elixir.Decimal.Error.«exception/1» disp v)
            .error (.error x)
          | r => .error (.error (.tuple #[.atom "case_clause", r]))) := by
  unfold «context/5»
  cx_maps
  split
  · rename_i h; simp at h
  simp only [rok_bind, rguard_true, rofExcept_ok,
    isMember_nil_atoms, hL, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«=</2_integers», «above_emax?/2», «below_emin?/2»]
  split
  · rename_i h; simp at h; omega
  have h34' : (L : Int) ≤ 34 := by omega
  have hmax : ¬ ((6144 : Int) < e + L - 1) := by omega
  simp only [rok_bind, rand_true, rofExcept_ok, Erlang.erlang.«>/2_integers»,
    Erlang.erlang.«</2_integers», h34', hmax, below, ite_true, ite_false, Term.true, Term.false,
    Erlang.erlang.«not/1»]
  rw [precision5_small s c e _ h34']
  simp only [rok_bind, rofExcept_ok]
  rw [exponent_limits_sub s c e _ _ pos lo below]
  simp only [rok_bind, rofExcept_ok]
  rw [merge_sub]
  simp only [rok_bind, rofExcept_ok]
  rfl

theorem context5_sub1 (disp : Dispatcher) (s : Int) (c L : Nat) (e : Int)
    (hL : «coef_length/1» (.integer c) = .ok (.integer L)) (pos : 0 < c) (h34 : L ≤ 34)
    (lo : -6176 ≤ e) (below : e + L - 1 < -6143) :
    «context/5» disp (dec s c e) .nil (.atom "false") (ctx (.list [.atom "subnormal"])) (.atom "nil") =
      .ok (dec s c e) := by
  rw [context5_sub disp _ s c L e hL pos h34 lo below, handle_error_ctx1]
  rfl

theorem context5_sub0 (disp : Dispatcher) (s : Int) (c L : Nat) (e : Int)
    (hL : «coef_length/1» (.integer c) = .ok (.integer L)) (pos : 0 < c) (h34 : L ≤ 34)
    (lo : -6176 ≤ e) (below : e + L - 1 < -6143) :
    «context/5» disp (dec s c e) .nil (.atom "false") (ctx .nil) (.atom "nil") =
      (Elixir.Decimal.Context.«set/1» disp (ctx (.list [.atom "subnormal"]))).bind
        (fun _ => .ok (dec s c e)) := by
  rw [context5_sub disp _ s c L e hL pos h34 lo below, handle_error_ctx0, rbind_assoc]
  rfl

/-- A process dictionary that holds no context, or the default context with
only the `subnormal` flag set, the one `context/1` raises on a representable
value. -/
def Good (env : Environment) : Prop :=
  env.pdict = [] ∨ env.pdict = [(.atom "$decimal_context", ctx (.list [.atom "subnormal"]))]

theorem good_fresh : Good {} := Or.inl rfl

theorem get1_eq (d : Dispatcher) (key : Term) : Erlang.erlang.«get/1» d key =
    Result.get (fun env => .ok ((env.pdict.findSome? fun (stored, value) =>
      if Term.equalExact (Term.fuel key stored) key stored then some value else none).getD
        (.atom "undefined"))) := rfl

theorem put2_eq (d : Dispatcher) (key value : Term) : Erlang.erlang.«put/2» d key value =
    Result.get (fun env => Result.set { env with pdict := Term.mapPut key value env.pdict }
      (.ok ((env.pdict.findSome? fun (stored, value) =>
        if Term.equalExact (Term.fuel key stored) key stored then some value else none).getD
          (.atom "undefined")))) := rfl

theorem bind_get' {α β : Type} (f : Environment → Result α) (g : α → Result β) :
    (Result.get f).bind g = .get (fun env => (f env).bind g) := rfl

theorem bind_set' {α β : Type} (e : Environment) (c : Result α) (g : α → Result β) :
    (Result.set e c).bind g = .set e (c.bind g) := rfl

theorem validate_ctx1 : Elixir.Decimal.Context.«validate!/1» (ctx (.list [.atom "subnormal"])) =
    .ok (.atom "ok") := rfl

theorem get0_run_nil {β : Type} (disp : Dispatcher) (env : Environment) (h : env.pdict = [])
    (k : Term → Result β) (ch : List ScheduleChoice) :
    ((Elixir.Decimal.Context.«get/0» disp).bind k).run env ch = (k (ctx .nil)).run env ch := by
  simp only [Elixir.Decimal.Context.«get/0», Elixir.Process.«get/2», get1_eq, bind, bind_get',
    Result.get_continuation_apply, h, List.findSome?_nil, Option.getD_none, rok_bind,
    Result.pure_eq_ok]

theorem get0_run_sub {β : Type} (disp : Dispatcher) (env : Environment)
    (h : env.pdict = [(.atom "$decimal_context", ctx (.list [.atom "subnormal"]))])
    (k : Term → Result β) (ch : List ScheduleChoice) :
    ((Elixir.Decimal.Context.«get/0» disp).bind k).run env ch =
      (k (ctx (.list [.atom "subnormal"]))).run env ch := by
  simp only [Elixir.Decimal.Context.«get/0», Elixir.Process.«get/2», get1_eq, bind, bind_get',
    Result.get_continuation_apply, h, List.findSome?_cons, Term.equalExact_eq_decide, Term.compareExact_self,
    decide_true, ite_true, Option.getD_some, rok_bind, Result.pure_eq_ok]

theorem set1_run {β : Type} (disp : Dispatcher) (env : Environment) (h : env.pdict = [])
    (k : Term → Result β) (ch : List ScheduleChoice) :
    ((Elixir.Decimal.Context.«set/1» disp (ctx (.list [.atom "subnormal"]))).bind k).run env ch =
      (k (.atom "ok")).run
        { env with pdict := [(.atom "$decimal_context", ctx (.list [.atom "subnormal"]))] } ch := by
  unfold Elixir.Decimal.Context.«set/1»
  cx_maps
  rw [validate_ctx1]
  simp only [Elixir.Process.«put/2», put2_eq, bind, bind_get', bind_set', Result.get_continuation_apply,
    Result.set_continuation_apply, h, List.findSome?_nil, Option.getD_none, rok_bind, rbind_assoc,
    Result.pure_eq_ok, rofExcept_ok, Term.mapPut]

theorem context4_ctx (disp : Dispatcher) (num sig st fl : Term) :
    «context/4» disp num sig st (ctx fl) = «context/5» disp num sig st (ctx fl) (.atom "nil") := by
  rfl

/-- `context/5` returns a representable value unchanged from either context a
`Good` dictionary holds, or sets the `subnormal` flag on the default one. -/
theorem context5_rep (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e ≤ 6111) (fl : Term)
    (hfl : fl = .nil ∨ fl = .list [.atom "subnormal"]) :
    «context/5» disp (dec s c e) .nil (.atom "false") (ctx fl) (.atom "nil") = .ok (dec s c e) ∨
      (fl = .nil ∧ «context/5» disp (dec s c e) .nil (.atom "false") (ctx fl) (.atom "nil") =
        (Elixir.Decimal.Context.«set/1» disp (ctx (.list [.atom "subnormal"]))).bind
          (fun _ => .ok (dec s c e))) := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · exact .inl (context5_zero disp fl s e lo (by omega))
  obtain ⟨L, hL, dL⟩ := coef_length_code c pos
  have h34 := digits_le_34 c L dL lt
  by_cases fast : -6143 ≤ e + L - 1
  · exact .inl (context5_fast disp fl s c L e hL pos h34 fast (by omega))
  rcases hfl with rfl | rfl
  · exact .inr ⟨rfl, context5_sub0 disp s c L e hL pos h34 lo (by omega)⟩
  · exact .inl (context5_sub1 disp s c L e hL pos h34 lo (by omega))

theorem context1_run {β : Type} (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e ≤ 6111)
    (env : Environment) (g : Good env) (k : Term → Result β) (ch : List ScheduleChoice) :
    ∃ env', Good env' ∧
      ((«context/1» disp (dec s c e)).bind k).run env ch = (k (dec s c e)).run env' ch := by
  simp only [«context/1», «context/2», «context/3», bind, rbind_assoc]
  rcases g with g | g
  · rw [get0_run_nil disp env g, context4_ctx]
    rcases context5_rep disp s c e lt lo hi .nil (.inl rfl) with h | ⟨-, h⟩
    · rw [h, rok_bind]
      exact ⟨env, Or.inl g, rfl⟩
    · rw [h, rbind_assoc, set1_run disp env g]
      simp only [rok_bind]
      exact ⟨_, Or.inr rfl, rfl⟩
  · rw [get0_run_sub disp env g, context4_ctx]
    rcases context5_rep disp s c e lt lo hi _ (.inr rfl) with h | ⟨h, -⟩
    · rw [h, rok_bind]
      exact ⟨env, Or.inr g, rfl⟩
    · cases h

end DecimalLaws
