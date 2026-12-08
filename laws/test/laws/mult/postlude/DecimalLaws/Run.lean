module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Context

@[expose] public section

open Lynx

/-!
`Decimal.context/1` as a computation over the process dictionary. The context it
reads is the default one with some flags (`Good`), and recording signals only
changes those flags, so `context/1` reaches a value that does not depend on the
flags and leaves the dictionary `Good` (`context_run`). A representable value
reaches itself: within the precision and the exponent limits it is returned as
is, and below emin `subnormal/3` keeps every digit and signals only Subnormal.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- The process dictionary entry `key` as `erlang:get/1` returns it. -/
def lookupD (env : Environment) (key : Term) : Term :=
  (env.pdict.findSome? fun (stored, value) =>
    if Term.equalExact (Term.fuel key stored) key stored then some value else none).getD (.atom "undefined")

theorem bind_get {α β : Type} (c : Environment → Result α) (k : α → Result β) :
    (Result.get c >>= k) = Result.get (fun e => c e >>= k) := rfl

theorem bind_set {α β : Type} (e : Environment) (c : Result α) (k : α → Result β) :
    (Result.set e c >>= k) = Result.set e (c >>= k) := rfl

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

theorem validate_ctx (f : Term) : Elixir.Decimal.Context.«validate!/1» (ctxT f) = .ok (.atom "ok") := rfl

/-- The process dictionary holds the default context with some flags, or none. -/
def Good (env : Environment) : Prop := ∃ fl : List String, readCtx env = ctxT (atoms fl)

theorem findSome_mapPut (key v : Term) (pdict : List (Term × Term))
    (self : Term.equalExact (Term.fuel key key) key key = true) :
    (List.findSome? (fun (x : Term × Term) =>
        if Term.equalExact (Term.fuel key x.fst) key x.fst = true then some x.snd else none)
      (Term.mapPut key v pdict)) = some v := by
  induction pdict with
  | nil => simp only [Term.mapPut, List.findSome?_cons, self, ↓reduceIte]
  | cons entry rest ih =>
    simp only [Term.mapPut]
    by_cases h : Term.equalExact (Term.fuel key entry.1) key entry.1 = true
    · simp only [h, ↓reduceIte, List.findSome?_cons]
    · simp only [h, ↓reduceIte, List.findSome?_cons, Bool.false_eq_true, ih]

theorem good_put (env : Environment) (fl : List String) :
    Good { env with pdict := Term.mapPut (.atom "$decimal_context") (ctxT (atoms fl)) env.pdict } := by
  refine ⟨fl, ?_⟩
  simp only [readCtx, lookupD]
  rw [findSome_mapPut _ _ _ (by rfl)]
  rfl

theorem record_spec (sl fl : List String)
    (hs : ∀ x ∈ sl, x ≠ "invalid_operation" ∧ x ≠ "division_by_zero") :
    ∃ fl' : List String, «record_signals/4» (atoms sl) (atoms fl)
      (.list [.atom "invalid_operation", .atom "division_by_zero"]) (.atom "nil") =
        .ok (.tuple #[atoms fl', .atom "nil"]) := by
  induction sl generalizing fl with
  | nil => exact ⟨fl, rfl⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := hs x (by simp)
    have trapless : Erlang.lists.«member/2» (.atom x)
        (.list [.atom "invalid_operation", .atom "division_by_zero"]) = .ok (.atom "false") := by
      have := member_atoms x ["invalid_operation", "division_by_zero"]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, h1, h2, ↓reduceIte] at this
      exact this
    rw [«record_signals/4».eq_def]
    simp only [atoms, List.map_cons]
    have mem := member_atoms x fl
    simp only [atoms] at mem
    simp only [mem, Lynx.Except.ok_bind, trapless, Erlang.erlang.«==/2_self», Lynx.Term.«true»,
      Lynx.Except.andAlso_true]
    by_cases hx : x ∈ fl
    · simp only [hx, ↓reduceIte]
      exact ih fl (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    · simp only [hx, ↓reduceIte, Lynx.Term.«false»]
      exact ih (x :: fl) (fun y hy => hs y (List.mem_cons_of_mem _ hy))

theorem update_flags (f g : Term) :
    Erlang.maps.«update/3» (.atom "flags") g (ctxT f) = .ok (ctxT g) := rfl

theorem isMember_ctx (f : Term) : Term.isMember (ctxT f) [.atom "false", .atom "nil"] = .atom "false" := by
  simp [Term.isMember]

theorem rguard_tt {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "true")) body next = body () := by
  simp

theorem rguard_ff {α : Type} (body next : Unit → Result α) :
    Result.guard (.ok (.atom "false")) body next = next () := by
  simp

theorem rbind_ok {α β : Type} (v : α) (k : α → Result β) : (Result.ok v >>= k) = k v := rfl

theorem rget_bind {β : Type} (f : Environment → Result β) : (get >>= f : Result β) = Result.get f := rfl

theorem rset_bind {β : Type} (e : Environment) (f : PUnit → Result β) :
    (set e >>= f : Result β) = Result.set e (f ()) := rfl

theorem is_map_ctx (f : Term) : Erlang.erlang.«is_map/1» (ctxT f) = .ok (.atom "true") := rfl

theorem dhe_run {α : Type} (d : Dispatcher) (sl fl : List String)
    (hs : ∀ x ∈ sl, x ≠ "invalid_operation" ∧ x ≠ "division_by_zero") (reason v : Term)
    (k : Term → Result α) (env : Environment) (ch : List ScheduleChoice)
    (hg : readCtx env = ctxT (atoms fl)) :
    ∃ env', Good env' ∧
      ((«do_handle_error/4» d (atoms sl) reason v (ctxT (atoms fl)) >>= k).run env ch =
        (k (.tuple #[.atom "ok", v])).run env' ch) := by
  obtain ⟨fl', hr⟩ := record_spec sl fl hs
  rw [«do_handle_error/4»]
  rw [isMember_ctx]
  simp only [rguard_ff, Lynx.Result.pure_eq_ok, rbind_ok]
  dl_maps
  simp only [hr, Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc, Erlang.erlang.«=/=/2»]
  by_cases same : Term.equalExact (Term.fuel (atoms fl') (atoms fl)) (atoms fl') (atoms fl) = true
  · simp only [same, ↓reduceIte, Lynx.Term.«false», rbind_ok]
    exact ⟨env, ⟨fl, hg⟩, rfl⟩
  · simp only [same, ↓reduceIte, Lynx.Term.«true», Bool.false_eq_true]
    rw [is_map_ctx]
    simp only [Lynx.Result.ofExcept_ok, rguard_tt]
    rw [update_flags]
    simp only [Lynx.Result.ofExcept_ok, rbind_ok, Elixir.Decimal.Context.«set/1»]
    dl_maps
    rw [validate_ctx]
    simp only [Lynx.Result.ofExcept_ok, rbind_ok, Elixir.Process.«put/2», Erlang.erlang.«put/2», bind_assoc,
      rget_bind, rset_bind, bind_get, bind_set, Result.get_continuation_apply,
      Result.set_continuation_apply]
    refine ⟨_, good_put env fl', ?_⟩
    split <;> rfl

theorem he_run {α : Type} (d : Dispatcher) (sigs : Term) (hs : Safe sigs) (fl : List String) (v : Term)
    (k : Term → Result α) (env : Environment) (ch : List ScheduleChoice)
    (hg : readCtx env = ctxT (atoms fl)) :
    ∃ env', Good env' ∧
      ((«handle_error/4» d sigs (.atom "nil") v (ctxT (atoms fl)) >>= k).run env ch =
        (k (.tuple #[.atom "ok", v])).run env' ch) := by
  obtain ⟨sl, rfl, hsl⟩ := hs
  cases sl with
  | nil => exact ⟨env, ⟨fl, hg⟩, rfl⟩
  | cons x xs =>
    have := dhe_run d (x :: xs) fl hsl (.atom "nil") v k env ch hg
    rw [«handle_error/4».eq_def]
    simp only [atoms, List.map_cons] at this ⊢
    rw [show Erlang.erlang.«is_list/1» (Term.list (Term.atom x :: List.map Term.atom xs)) =
      .ok (.atom "true") from rfl]
    simp only [Lynx.Result.ofExcept_ok, rguard_tt]
    exact this

theorem isMember_nil : Term.isMember (.atom "nil") [.atom "false", .atom "nil"] = .atom "true" := rfl

theorem not_t : Erlang.erlang.«not/1» (.atom "true") = .ok (.atom "false") := rfl

theorem not_f : Erlang.erlang.«not/1» (.atom "false") = .ok (.atom "true") := rfl

theorem randAlso_t (r : Result) (b : Bool) : Result.andAlso (.ok (.atom "true")) r b = r := rfl

theorem randAlso_f (r : Result) (b : Bool) :
    Result.andAlso (.ok (.atom "false")) r b = .ok (.atom "false") := rfl

macro "dl_walk" hg:ident : tactic => `(tactic| (
  simp only [«context/1», «context/2», «context/3», ctx_get_bind, bind_get,
    Result.get_continuation_apply]
  rw [$hg:ident]
  simp only [«context/4»]
  dl_maps
  rw [«context/5»]
  dl_maps
  split
  · rename_i h; simp at h
  split
  · rename_i h; simp at h; omega
  simp only [isMember_nil, rguard_tt, coef_length_spec, Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», Erlang.erlang.«=</2_integers»,
    «above_emax?/2», «below_emin?/2», Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers»,
    Lynx.Result.pure_eq_ok]))

theorem nd_le_34 (m : Nat) (h : (m : Int) < 10 ^ 34) : nd m ≤ 34 := by
  obtain ⟨n1, n2, n3⟩ := nd_int m
  by_cases c : nd m ≤ 34
  · exact c
  · rcases n3 with n3 | n3
    · omega
    · have := ipow_le (show 34 ≤ nd m - 1 by omega)
      omega

/-- `context/1` reaches its value from the default context with any flags, and
leaves the process dictionary holding such a context. -/
theorem context_run (s c e : Int) (hc : 0 ≤ c) : ∃ v : Term,
    (c < 10 ^ 34 → -6176 ≤ e → e ≤ 6111 → v = dec s c e) ∧
    ∀ {α : Type} (d : Dispatcher) (k : Term → Result α) (env : Environment) (ch : List ScheduleChoice),
      Good env → ∃ env', Good env' ∧
        ((«context/1» d (dec s c e) >>= k).run env ch = (k v).run env' ch) := by
  by_cases hc0 : c = 0
  · subst hc0
    obtain ⟨v, es, hes, hel, hrep⟩ := el_zero s e (.integer 1) (dec s 0 e) (.atom "false") .nil
    obtain ⟨sigs, hsigs, hm⟩ := merge_safe .nil es ⟨[], rfl, by simp⟩ hes
    refine ⟨v, fun _ h1 h2 => (hrep h1 (by omega)).1, ?_⟩
    intro α d k env ch ⟨fl, hg⟩
    simp only [«context/1», «context/2», «context/3», ctx_get_bind, bind_get,
      Result.get_continuation_apply]
    rw [hg]
    simp only [«context/4»]
    dl_maps
    rw [«context/5»]
    dl_maps
    split
    · rename_i h; simp at h
    rw [el_irrel _ _ _ _ (atoms fl), hel]
    simp only [Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc, hm]
    exact he_run d sigs hsigs fl v _ env ch hg
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  have hm : m ≠ 0 := by omega
  by_cases fast : (nd m : Int) ≤ 34 ∧ ¬ 6144 < e + nd m - 1 ∧ ¬ e + nd m - 1 < -6143
  · refine ⟨dec s m e, fun _ _ _ => rfl, ?_⟩
    intro α d k env ch ⟨fl, hg⟩
    dl_walk hg
    simp (disch := omega) only [ite_t, ite_f, Lynx.Term.«true», Lynx.Term.«false», not_f,
      randAlso_t, Lynx.Result.ofExcept_ok, rbind_ok]
    exact ⟨env, ⟨fl, hg⟩, rfl⟩
  by_cases small : nd m ≤ 34
  · obtain ⟨v, es, hes, hel⟩ := el_nonzero s m e (nd m) m e .nil (by omega) (by omega)
    obtain ⟨sigs, hsigs, hmg⟩ := merge_safe .nil es ⟨[], rfl, by simp⟩ hes
    refine ⟨v, ?_, ?_⟩
    · intro h1 h2 h3
      have := nd_int m
      have := nd_le_34 m h1
      have ex := el_exact s m e (nd m) .nil (by omega) h2 (by omega)
      rw [hel] at ex
      simp only [Except.ok.injEq, Term.tuple.injEq] at ex
      have := congrArg Array.toList ex
      simp only [List.cons.injEq] at this
      exact this.1
    · intro α d k env ch ⟨fl, hg⟩
      dl_walk hg
      by_cases a2 : 6144 < e + nd m - 1 <;> by_cases a3 : e + nd m - 1 < -6143 <;> (try (exfalso; omega)) <;>
        simp (disch := omega) only [ite_t, ite_f, Lynx.Term.«true», Lynx.Term.«false», not_t, not_f,
          randAlso_t, randAlso_f, Lynx.Result.ofExcept_ok, rbind_ok] <;>
        rw [precision_small s m e (nd m) small] <;>
        simp only [Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc] <;>
        rw [el_irrel _ _ _ _ (atoms fl), hel] <;>
        simp only [Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc, hmg] <;>
        exact he_run d sigs hsigs fl v _ env ch hg
  obtain ⟨c', e', ps, hc', hps, hp⟩ := precision_big s m e (nd m) (by omega) (by omega)
  obtain ⟨v, es, hes, hel⟩ : ∃ v es, Safe es ∧
      «exponent_limits/5» (dec s c' e') (.integer 34) (ctxT .nil) (dec s m e) (.atom "false") =
        .ok (.tuple #[v, es]) := by
    by_cases z : c' = 0
    · subst z
      obtain ⟨v, es, hes, hel, -⟩ := el_zero s e' (.integer 34) (dec s m e) (.atom "false") .nil
      exact ⟨v, es, hes, hel⟩
    · exact el_nonzero s c' e' 34 m e .nil z (by omega)
  obtain ⟨sigs, hsigs, hmg⟩ := merge_safe ps es hps hes
  refine ⟨v, fun h1 _ _ => absurd (nd_le_34 m h1) small, ?_⟩
  intro α d k env ch ⟨fl, hg⟩
  dl_walk hg
  simp (disch := omega) only [ite_f, Lynx.Term.«true», Lynx.Term.«false», 
    randAlso_f, rbind_ok]
  rw [hp]
  simp only [Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc]
  rw [el_irrel _ _ _ _ (atoms fl), hel]
  simp only [Lynx.Result.ofExcept_ok, rbind_ok, bind_assoc, hmg]
  exact he_run d sigs hsigs fl v _ env ch hg


end DecimalLaws
