module

public import Lynx
public import DecimalLaws.Digits
public import DecimalLaws.Code
public import DecimalLaws.Context
public import Elixir.Decimal.NormalizeLawsTest
public import Elixir.DecimalLaws
public import Erlang.program

@[expose] public section

open Lynx

/-!
`normalize/1` run against a process dictionary in which `Decimal.Context.get/0`
finds the default context, or the default context with the `subnormal` flag
(`Good`). It returns the stripped decimal and leaves such a dictionary.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- A process dictionary that holds no context, or the default context with
only the `subnormal` flag set, the one `normalize/1` raises. -/
def Good (env : Environment) : Prop :=
  env.pdict = [] ∨ env.pdict = [(.atom "$decimal_context", ctx (.list [.atom "subnormal"]))]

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
  dl_maps
  rw [validate_ctx1]
  simp only [Elixir.Process.«put/2», put2_eq, bind, bind_get', bind_set', Result.get_continuation_apply,
    Result.set_continuation_apply, h, List.findSome?_nil, Option.getD_none, rok_bind, rbind_assoc,
    Result.pure_eq_ok, rofExcept_ok, Term.mapPut]

theorem context4_ctx (disp : Dispatcher) (num sig st fl : Term) :
    «context/4» disp num sig st (ctx fl) = «context/5» disp num sig st (ctx fl) (.atom "nil") := by
  rfl

theorem context1_run {β : Type} (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (pos : 0 < c) (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e + ndigits c - 1 ≤ 6144)
    (env : Environment) (g : Good env) (k : Term → Result β) (ch : List ScheduleChoice) :
    ∃ env', Good env' ∧
      ((«context/1» disp (dec s c e)).bind k).run env ch = (k (dec s c e)).run env' ch := by
  simp only [«context/1», «context/2», «context/3», bind, rbind_assoc]
  rcases g with g | g
  · rw [get0_run_nil disp env g]
    rw [context4_ctx]
    by_cases fast : -6143 ≤ e + ndigits c - 1
    · rw [context5_fast disp _ s c e pos lt fast hi, rok_bind]
      exact ⟨env, Or.inl g, rfl⟩
    · rw [context5_sub0 disp s c e pos lt lo (by omega), rbind_assoc, set1_run disp env g]
      simp only [rok_bind]
      exact ⟨_, Or.inr rfl, rfl⟩
  · rw [get0_run_sub disp env g]
    rw [context4_ctx]
    by_cases fast : -6143 ≤ e + ndigits c - 1
    · rw [context5_fast disp _ s c e pos lt fast hi, rok_bind]
      exact ⟨env, Or.inr g, rfl⟩
    · rw [context5_sub1 disp s c e pos lt lo (by omega), rok_bind]
      exact ⟨env, Or.inr g, rfl⟩

theorem normalize_run {β : Type} (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e + ndigits c - 1 ≤ 6144)
    (env : Environment) (g : Good env) (k : Term → Result β) (ch : List ScheduleChoice) :
    ∃ env', Good env' ∧
      ((«normalize/1» disp (dec s c e)).bind k).run env ch =
        (k (dec s (strip c e).1 (strip c e).2)).run env' ch := by
  unfold «normalize/1»
  dl_maps
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · have h0 : ((0 : Nat) : Int) = 0 := rfl
    simp only [Erlang.erlang.«==/2_integers», h0, ite_true, Term.true, rofExcept_ok, rok_bind]
    have : strip 0 e = (0, 0) := by simp [strip]
    rw [this]
    exact ⟨env, g, rfl⟩
  have nz : ¬ ((c : Int) = 0) := by omega
  simp only [Erlang.erlang.«==/2_integers», nz, ite_false, Term.false, rofExcept_ok, rok_bind,
    Erlang.erlang.«rem/2_nonneg» (c : Int) 10 (by omega) (by decide), Erlang.erlang.«/=/2_integers»]
  by_cases r : c % 10 = 0
  · have r' : (c : Int) % 10 = 0 := by omega
    simp only [r', ite_true, rofExcept_ok, rok_bind, strip_code]
    obtain ⟨k', hc, he, hr, hp⟩ := strip_spec c e pos
    have hk := ndigits_mul (strip c e).1 k' hp
    rw [← hc] at hk
    have le : (strip c e).1 ≤ c := by
      have h1 : 1 ≤ 10 ^ k' := Nat.pow_pos (by omega)
      calc (strip c e).1 = (strip c e).1 * 1 := (Nat.mul_one _).symm
        _ ≤ (strip c e).1 * 10 ^ k' := Nat.mul_le_mul_left _ h1
        _ = c := hc.symm
    exact context1_run disp s _ _ hp (by omega) (by omega) (by omega) env g k ch
  · have r' : ¬ (c : Int) % 10 = 0 := by omega
    simp only [r', ite_false, Term.true]
    rw [strip_self c e r]
    exact context1_run disp s c e pos lt lo hi env g k ch

/-- `context1_run` extended to a zero coefficient, which `context/1` returns
unchanged without touching the process dictionary. -/
theorem context1_run_any {β : Type} (disp : Dispatcher) (s : Int) (c : Nat) (e : Int)
    (lt : c < 10 ^ 34) (lo : -6176 ≤ e) (hi : e + ndigits c - 1 ≤ 6144)
    (env : Environment) (g : Good env) (k : Term → Result β) (ch : List ScheduleChoice) :
    ∃ env', Good env' ∧
      ((«context/1» disp (dec s c e)).bind k).run env ch = (k (dec s c e)).run env' ch := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · have h0 : ndigits 0 = 1 := by simp [ndigits]
    simp only [«context/1», «context/2», «context/3», bind, rbind_assoc]
    rcases g with g | g
    · rw [get0_run_nil disp env g, context4_ctx, context5_zero disp _ s e lo (by omega), rok_bind]
      exact ⟨env, Or.inl g, rfl⟩
    · rw [get0_run_sub disp env g, context4_ctx, context5_zero disp _ s e lo (by omega), rok_bind]
      exact ⟨env, Or.inr g, rfl⟩
  · exact context1_run disp s c e pos lt lo hi env g k ch

end DecimalLaws
