module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Digits

@[expose] public section

open Lynx

/-!
The pure parts of `Decimal.context/5` on finite decimals in the default context,
`ctxT f`, whatever its flags `f`: rounding to the precision (`precision/5`), the
exponent limits (`exponent_limits/5`, with `subnormal/3` and
`overflow_result/2`), and merging the signals (`merge_signals/3`). Each returns
for every finite input, and the signals they raise are never ones the default
context traps (`Safe`). Their results do not depend on the flags (`el_irrel`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- A finite `Decimal` struct as `Decimal` builds them. -/
abbrev dec (s c e : Int) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "sign", .integer s),
    (.atom "coef", .integer c), (.atom "exp", .integer e)]

/-- The default context with the flags `f`. -/
abbrev ctxT (f : Term) : Term :=
  .map [(.atom "flags", f), (.atom "precision", .integer 34),
    (.atom "__struct__", .atom "Elixir.Decimal.Context"), (.atom "rounding", .atom "half_up"),
    (.atom "emax", .integer 6144), (.atom "emin", .integer (-6143)),
    (.atom "traps", .cons (.atom "invalid_operation") (.cons (.atom "division_by_zero") .nil))]

macro "dl_maps" : tactic => `(tactic| simp only [Term.getMapKeys, List.mapM_cons, List.mapM_nil,
    List.find?_cons, Term.equalExact_eq_decide, Term.compareExact_atoms,
    Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_true, decide_false, Option.map_some,
    Option.bind_some, Option.getD_some, Option.pure_def, Option.bind_eq_bind, List.find?_nil,
    Option.map_none, Option.bind_none, Option.getD_none])

theorem isMember_int (x : Int) :
    Term.isMember (.integer x) [.atom "false", .atom "nil"] = .atom "false" := rfl

theorem atom_eq_atom (a b : String) :
    Erlang.erlang.«==/2» (.atom a) (.atom b) = .ok (if a = b then Term.true else Term.false) := by
  by_cases h : a = b
  · subst h; simp [Erlang.erlang.«==/2»]
  · simp [Erlang.erlang.«==/2», h]

theorem atom_ne_atom (a b : String) :
    Erlang.erlang.«/=/2» (.atom a) (.atom b) = .ok (if a = b then Term.false else Term.true) := by
  by_cases h : a = b
  · subst h; simp [Erlang.erlang.«/=/2»]
  · simp [Erlang.erlang.«/=/2», h]

theorem guard_tt {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "true")) body next = body () := by
  simp

theorem guard_ff {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (.atom "false")) body next = next () := by
  simp

macro "dl_eval" : tactic => `(tactic| simp only [isMember_int, atom_eq_atom, atom_ne_atom,
    String.reduceEq, ↓reduceIte, Lynx.Term.«true», Lynx.Term.«false», guard_tt, guard_ff,
    Lynx.Except.andAlso_true, Lynx.Except.andAlso_false, Lynx.Except.orElse_true,
    Lynx.Except.orElse_false, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
    Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers», Erlang.erlang.«=</2_integers»,
    Erlang.erlang.«>=/2_integers», Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«*/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«/=/2_integers»])

theorem precision_small (s c e : Int) (d : Nat) (hd : d ≤ 34) :
    «precision/5» (dec s c e) (.integer d) (.integer 34) (.atom "half_up") (.atom "false") =
      .ok (.tuple #[dec s c e, .nil, .integer d]) := by
  rw [«precision/5»]
  dl_maps
  dl_eval
  simp (disch := omega) only [ite_f]

/-- An Erlang boolean. -/
def IsBool (t : Term) : Prop := t = .atom "true" ∨ t = .atom "false"

theorem min_int (x y : Int) :
    Erlang.erlang.«min/2» (.integer x) (.integer y) = .ok (.integer (min x y)) := by
  simp only [Erlang.erlang.«min/2», Term.compare_integers, Int.isLE_compare]
  by_cases h : x ≤ y
  · simp [h, Int.min_def]
  · simp [h, Int.min_def]

theorem split_digits_spec (c : Int) (k : Nat) (st : Term) (hc : 0 ≤ c) (hst : IsBool st) :
    ∃ q g r, «split_digits/3» (.integer c) (.integer k) st = .ok (.tuple #[.integer q, .integer g, r]) ∧
      0 ≤ q ∧ 0 ≤ g ∧ IsBool r := by
  rw [«split_digits/3».eq_def]
  split
  · rename_i heq
    exact ⟨c, 0, st, rfl, hc, by omega, hst⟩
  · rw [Erlang.erlang.«div/2_nonneg» _ _ hc (by decide), Erlang.erlang.«rem/2_nonneg» _ _ hc (by decide)]
    exact ⟨_, _, st, rfl, Int.ediv_nonneg hc (by decide), Int.emod_nonneg _ (by decide), hst⟩
  · rename_i h0 h1
    have hk : 2 ≤ k := by
      by_cases a : k = 0
      · subst a; exact absurd rfl h0
      by_cases b : k = 1
      · subst b; exact absurd rfl h1
      omega
    have e : (k : Int) - 1 = ((k - 1 : Nat) : Int) := by omega
    simp only [Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind, e, pow10_spec, Erlang.erlang.«*/2_integers»]
    have hp : 0 < (10 : Int) ^ (k - 1) := Int.pow_pos (by decide)
    generalize (10 : Int) ^ (k - 1) = P at *
    have h1 : 0 ≤ c % (P * 10) := Int.emod_nonneg _ (by omega)
    have h2 : 0 ≤ c / (P * 10) := Int.ediv_nonneg hc (by omega)
    have h3 : 0 ≤ c % (P * 10) / P := Int.ediv_nonneg h1 (by omega)
    have h4 : 0 ≤ c % (P * 10) % P := Int.emod_nonneg _ (by omega)
    rw [Erlang.erlang.«div/2_nonneg» _ _ hc (by omega), Erlang.erlang.«rem/2_nonneg» _ _ hc (by omega)]
    simp only [Lynx.Except.ok_bind]
    rw [Erlang.erlang.«div/2_nonneg» _ _ h1 (by omega), Erlang.erlang.«rem/2_nonneg» _ _ h1 (by omega)]
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«/=/2_integers», Lynx.Except.pure_eq_ok]
    rcases hst with rfl | rfl
    · exact ⟨_, _, _, rfl, h2, h3, .inl rfl⟩
    · by_cases r0 : c % (P * 10) % P = 0
      · simp only [r0, ↓reduceIte, Lynx.Term.«false», Lynx.Except.orElse_false]
        exact ⟨_, _, _, rfl, h2, h3, .inr rfl⟩
      · simp only [r0, ↓reduceIte, Lynx.Term.«true», Lynx.Except.orElse_false]
        exact ⟨_, _, _, rfl, h2, h3, .inl rfl⟩

/-- A list of signals, none of which the default context traps. -/
def Safe (t : Term) : Prop :=
  ∃ l : List String, t = Term.list (l.map .atom) ∧
    ∀ x ∈ l, x ≠ "invalid_operation" ∧ x ≠ "division_by_zero"

theorem isMember_t : Term.isMember (.atom "true") [.atom "false", .atom "nil"] = .atom "false" := rfl

theorem isMember_f : Term.isMember (.atom "false") [.atom "false", .atom "nil"] = .atom "true" := rfl

theorem pow10_34 : «pow10/1» (.integer 34) = .ok (.integer (10 ^ 34)) := pow10_spec 34

theorem precision_big (s c e : Int) (d : Nat) (hc : 0 ≤ c) (hd : 34 < d) :
    ∃ c' e' ps, 0 ≤ c' ∧ Safe ps ∧
      «precision/5» (dec s c e) (.integer d) (.integer 34) (.atom "half_up") (.atom "false") =
        .ok (.tuple #[dec s c' e', ps, .integer 34]) := by
  rw [«precision/5»]
  dl_maps
  dl_eval
  simp (disch := omega) only [ite_t]
  rw [«do_precision/7»]
  simp only [min_int, show min (d : Int) 34 = 34 by omega, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers»]
  have he : (d : Int) - 34 = ((d - 34 : Nat) : Int) := by omega
  rw [he]
  obtain ⟨q, g, r, sd, hq, hg, hr⟩ := split_digits_spec c (d - 34) (.atom "false") hc (.inr rfl)
  rw [sd]
  simp only [Lynx.Except.ok_bind, «increment?/5», Erlang.erlang.«>=/2_integers», pow10_34]
  have safe1 : Safe (Term.list [Term.atom "rounded"]) := ⟨["rounded"], rfl, by simp⟩
  have safe2 : Safe (Term.list [Term.atom "inexact", Term.atom "rounded"]) :=
    ⟨["inexact", "rounded"], rfl, by simp⟩
  rcases hr with rfl | rfl <;> by_cases g5 : 5 ≤ g <;> by_cases g0 : g = 0 <;>
    by_cases t1 : q = 10 ^ 34 <;> by_cases t2 : q + 1 = 10 ^ 34 <;>
    simp only [Int.reducePow] at t1 t2 ⊢ <;> (try (exfalso; omega)) <;>
    simp (disch := omega) only [ite_t, ite_f, isMember_t, isMember_f,
      guard_tt, guard_ff, Lynx.Term.«true», Lynx.Term.«false», Lynx.Except.ok_bind,
      Erlang.erlang.«/=/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«+/2_integers»,
      Lynx.Except.orElse_true, Lynx.Except.orElse_false, Lynx.Except.pure_eq_ok,
      Erlang.erlang.«div/2_nonneg»] <;>
    refine ⟨_, _, _, ?_, ?_, rfl⟩ <;> first | omega | exact safe1 | exact safe2

theorem max_int (x y : Int) :
    Erlang.erlang.«max/2» (.integer x) (.integer y) = .ok (.integer (max x y)) := by
  simp only [Erlang.erlang.«max/2», Term.compare_integers, Int.isGE_compare]
  by_cases h : y ≤ x
  · simp [h, Int.max_def]; omega
  · simp [h, Int.max_def]; omega

theorem etiny_spec (f : Term) : «etiny/1» (ctxT f) = .ok (.integer (-6176)) := by
  rw [«etiny/1»]
  dl_maps
  rfl

theorem overflow_spec (s c e : Int) (f : Term) :
    ∃ v, «overflow_result/2» (dec s c e) (ctxT f) = .ok v := by
  rw [«overflow_result/2»]
  dl_maps
  simp only [«overflow_to_infinity?/2»]
  dl_eval
  exact ⟨_, rfl⟩

theorem subnormal_exact (s c e : Int) (f : Term) (he : -6176 ≤ e) :
    «subnormal/3» (dec s c e) (.atom "false") (ctxT f) =
      .ok (.tuple #[dec s c e, .list [.atom "subnormal"]]) := by
  rw [«subnormal/3»]
  dl_maps
  rw [etiny_spec]
  simp only [ Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», max_int,
    show max (-6176 - e) 0 = 0 by omega]
  dl_eval
  rfl

theorem drop_digits_spec (c : Int) (k : Nat) (hc : 0 ≤ c) :
    ∃ q g r, «drop_digits/3» (.integer c) (.integer k) (.atom "false") =
      .ok (.tuple #[.integer q, .integer g, r]) ∧ 0 ≤ q ∧ 0 ≤ g ∧ IsBool r := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  rw [«drop_digits/3»]
  simp only [coef_length_spec, Lynx.Except.ok_bind, Erlang.erlang.«>/2_integers»]
  by_cases h : (nd m : Int) < k
  · simp only [h, ↓reduceIte, Lynx.Term.«true», Lynx.Except.pure_eq_ok]
    exact ⟨0, 0, _, rfl, by omega, by omega, .inl rfl⟩
  · simp only [h, ↓reduceIte, Lynx.Term.«false»]
    exact split_digits_spec _ _ _ hc (.inr rfl)

theorem subnormal_spec (s c e : Int) (f : Term) (hc : 0 ≤ c) :
    ∃ v es, Safe es ∧ «subnormal/3» (dec s c e) (.atom "false") (ctxT f) = .ok (.tuple #[v, es]) := by
  by_cases he : -6176 ≤ e
  · exact ⟨_, _, ⟨["subnormal"], rfl, by simp⟩, subnormal_exact s c e f he⟩
  rw [«subnormal/3»]
  dl_maps
  rw [etiny_spec]
  have hd : max (-6176 - e) 0 = ((-6176 - e).toNat : Int) := by omega
  simp only [Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», max_int, hd]
  obtain ⟨q, g, r, dd, hq, hg, hr⟩ := drop_digits_spec c (-6176 - e).toNat hc
  rw [Erlang.erlang.«==/2_integers», ite_f (by omega)]
  simp only [Lynx.Term.«false», Lynx.Except.andAlso_false, Lynx.Except.ok_bind, dd, «increment?/5»,
    Erlang.erlang.«>=/2_integers», Lynx.Except.pure_eq_ok]
  have s5 : Safe (Term.list [.atom "underflow", .atom "subnormal", .atom "inexact", .atom "rounded",
      .atom "clamped"]) := ⟨["underflow", "subnormal", "inexact", "rounded", "clamped"], rfl, by simp⟩
  have s4 : Safe (Term.list [.atom "underflow", .atom "subnormal", .atom "inexact", .atom "rounded"]) :=
    ⟨["underflow", "subnormal", "inexact", "rounded"], rfl, by simp⟩
  have s2 : Safe (Term.list [.atom "subnormal", .atom "rounded"]) :=
    ⟨["subnormal", "rounded"], rfl, by simp⟩
  have s1 : Safe (Term.list [.atom "subnormal"]) := ⟨["subnormal"], rfl, by simp⟩
  rcases hr with rfl | rfl <;> by_cases g5 : 5 ≤ g <;> by_cases g0 : g = 0 <;>
    by_cases q0 : q = 0 <;> by_cases q1 : q + 1 = 0 <;> (try (exfalso; omega)) <;>
    simp (disch := omega) only [ite_t, ite_f, isMember_t, isMember_f,
      guard_tt, guard_ff, Lynx.Term.«true», Lynx.Term.«false», Lynx.Except.ok_bind,
      Erlang.erlang.«/=/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«+/2_integers»,
      Erlang.erlang.«>/2_integers», Lynx.Except.orElse_true, Lynx.Except.orElse_false,
      atom_ne_atom, String.reduceEq, ↓reduceIte, Lynx.Except.andAlso_true] <;>
    first
      | exact ⟨_, _, s5, rfl⟩ | exact ⟨_, _, s4, rfl⟩ | exact ⟨_, _, s2, rfl⟩ | exact ⟨_, _, s1, rfl⟩

theorem isMember_int_special (x : Int) :
    Term.isMember (.integer x) [.atom "NaN", .atom "inf"] = .atom "false" := rfl

theorem int_ne_atom (x : Int) (a : String) :
    Erlang.erlang.«/=/2» (.integer x) (.atom a) = .ok (.atom "true") := by
  simp [Erlang.erlang.«/=/2»]

theorem update_exp (s c e x : Int) :
    Erlang.maps.«update/3» (.atom "exp") (.integer x) (dec s c e) = .ok (dec s c x) := rfl

theorem is_map_dec (s c e : Int) : Erlang.erlang.«is_map/1» (dec s c e) = .ok (.atom "true") := rfl

theorem el_zero (s e : Int) (dd U st f : Term) :
    ∃ v es, Safe es ∧ «exponent_limits/5» (dec s 0 e) dd (ctxT f) U st = .ok (.tuple #[v, es]) ∧
      (-6176 ≤ e → e ≤ 6144 → v = dec s 0 e ∧ es = .nil) := by
  rw [«exponent_limits/5»]
  dl_maps
  simp only [isMember_int_special, guard_ff, int_ne_atom, Lynx.Except.andAlso_true, is_map_dec, guard_tt,
    update_exp, Erlang.erlang.«>/2_integers», Lynx.Except.ok_bind]
  rw [etiny_spec]
  have sc : Safe (Term.list [Term.atom "clamped"]) := ⟨["clamped"], rfl, by simp⟩
  have sn : Safe Term.nil := ⟨[], rfl, by simp⟩
  by_cases h1 : 6144 < e <;> by_cases h2 : e < -6176 <;> (try (exfalso; omega)) <;>
    simp (disch := omega) only [ite_t, ite_f, Lynx.Term.«true», Lynx.Term.«false», Lynx.Except.ok_bind,
      Erlang.erlang.«</2_integers», update_exp, Lynx.Except.pure_eq_ok]
  · exact ⟨_, _, sc, rfl, by omega⟩
  · exact ⟨_, _, sc, rfl, by omega⟩
  · exact ⟨_, _, sn, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem el_nonzero (s c' e' dd c e : Int) (f : Term) (hc' : c' ≠ 0) (hc : 0 ≤ c) :
    ∃ v es, Safe es ∧ «exponent_limits/5» (dec s c' e') (.integer dd) (ctxT f) (dec s c e)
      (.atom "false") = .ok (.tuple #[v, es]) := by
  rw [«exponent_limits/5»]
  dl_maps
  simp only [isMember_int_special, guard_ff]
  split
  · rename_i heq; simp at heq; omega
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  obtain ⟨ov, hov⟩ := overflow_spec s c' e' f
  obtain ⟨sv, ses, hses, hsub⟩ := subnormal_spec s m e f hc
  have s3 : Safe (Term.list [Term.atom "overflow", Term.atom "inexact", Term.atom "rounded"]) :=
    ⟨["overflow", "inexact", "rounded"], rfl, by simp⟩
  have sn : Safe Term.nil := ⟨[], rfl, by simp⟩
  simp only [«above_emax?/2», «below_emin?/2», Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», coef_length_spec, hov, hsub]
  by_cases h1 : 6144 < e' + dd - 1 <;> by_cases h2 : e' + dd - 1 < -6143 <;>
    by_cases h3 : e' + dd - 1 = -6143 <;> by_cases h4 : e + nd m - 1 < -6143 <;>
    (try (exfalso; omega)) <;>
    simp (disch := omega) only [ite_t, ite_f, Lynx.Term.«true», Lynx.Term.«false», Lynx.Except.ok_bind,
      Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers», Erlang.erlang.«==/2_integers»,
      atom_ne_atom, String.reduceEq, ↓reduceIte, Lynx.Except.andAlso_true, Lynx.Except.andAlso_false,
      guard_tt, guard_ff] <;>
    first | exact ⟨_, _, hses, rfl⟩ | exact ⟨_, _, s3, rfl⟩ | exact ⟨_, _, sn, rfl⟩

theorem el_exact (s c e dd : Int) (f : Term) (hc : c ≠ 0) (he : -6176 ≤ e) (hb : e + dd - 1 < -6143) :
    «exponent_limits/5» (dec s c e) (.integer dd) (ctxT f) (dec s c e) (.atom "false") =
      .ok (.tuple #[dec s c e, .list [.atom "subnormal"]]) := by
  rw [«exponent_limits/5»]
  dl_maps
  simp only [isMember_int_special, guard_ff]
  split
  · rename_i heq; simp at heq; omega
  simp only [«above_emax?/2», «below_emin?/2», Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers», subnormal_exact s c e f he]
  simp (disch := omega) only [ite_t, ite_f, Lynx.Term.«true», Lynx.Term.«false», Lynx.Except.ok_bind,
    Erlang.erlang.«>/2_integers», Erlang.erlang.«</2_integers», atom_ne_atom, String.reduceEq,
    ↓reduceIte, Lynx.Except.andAlso_true, guard_tt, guard_ff]

/-- A proper list of atoms. -/
abbrev atoms (l : List String) : Term := Term.list (l.map .atom)

theorem member_atoms (a : String) (l : List String) :
    Erlang.lists.«member/2» (.atom a) (atoms l) = .ok (if a ∈ l then Term.true else Term.false) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [atoms, List.map_cons, Erlang.lists.«member/2»] at ih ⊢
    by_cases h : a = x
    · subst h; simp
    · simp [Term.equalExact_eq_decide, Term.compareExact_atoms, h, ih]

theorem reverse2_atoms (l acc : List String) :
    Erlang.lists.«reverse/2» (atoms l) (atoms acc) = .ok (atoms (l.reverse ++ acc)) := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [atoms, List.map_cons, Erlang.lists.«reverse/2»] at ih ⊢
    have := ih (x :: acc)
    simp only [List.map_cons] at this
    simp [this]

theorem reverse_atoms (l : List String) :
    Erlang.lists.«reverse/1» (atoms l) = .ok (atoms l.reverse) := by
  match l with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: rest =>
    have := reverse2_atoms (c :: rest) [b, a]
    simp only [atoms, List.map_cons, List.map_nil] at this ⊢
    rw [Erlang.lists.«reverse/1».eq_def]
    simp only
    rw [this]
    simp

theorem put_uniq_atom (l : List String) (a : String) :
    ∃ r : List String, «put_uniq/2» (atoms l) (.atom a) = .ok (atoms r) ∧ ∀ x ∈ r, x ∈ l ∨ x = a := by
  rw [«put_uniq/2».eq_def]
  simp only [member_atoms, Lynx.Except.ok_bind]
  by_cases h : a ∈ l
  · simp only [h, ↓reduceIte, Lynx.Term.«true»]
    exact ⟨l, rfl, fun x hx => .inl hx⟩
  · simp only [h, ↓reduceIte, Lynx.Term.«false»]
    refine ⟨a :: l, rfl, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact .inr h
    · exact .inl h

theorem put_uniq_list (m l : List String) :
    ∃ r : List String, «put_uniq/2» (atoms l) (atoms m) = .ok (atoms r) ∧ ∀ x ∈ r, x ∈ l ∨ x ∈ m := by
  induction m generalizing l with
  | nil => exact ⟨l, by rw [«put_uniq/2».eq_def]; rfl, fun x hx => .inl hx⟩
  | cons a m ih =>
    obtain ⟨r1, h1, s1⟩ := put_uniq_atom l a
    obtain ⟨r2, h2, s2⟩ := ih r1
    refine ⟨r2, ?_, ?_⟩
    · rw [«put_uniq/2».eq_def]
      simp only [atoms, List.map_cons] at h1 h2 ⊢
      simp only [h1, Lynx.Except.ok_bind, h2]
    · intro x hx
      rcases s2 x hx with h | h
      · rcases s1 x h with h | h
        · exact .inl h
        · exact .inr (h ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ h)

theorem safe_of_sub {l r : List String} (hl : ∀ x ∈ l, x ≠ "invalid_operation" ∧ x ≠ "division_by_zero")
    (sub : ∀ x ∈ r, x ∈ l) : Safe (atoms r) :=
  ⟨r, rfl, fun x hx => hl x (sub x hx)⟩

theorem cons_eq_nil (h t : Term) : Erlang.erlang.«==/2» (.cons h t) .nil = .ok (.atom "false") := by
  simp [Erlang.erlang.«==/2»]

theorem merge_safe (ps es : Term) (hps : Safe ps) (hes : Safe es) :
    ∃ sigs, Safe sigs ∧ «merge_signals/3» .nil ps es = .ok sigs := by
  obtain ⟨l1, rfl, h1⟩ := hps
  obtain ⟨l2, rfl, h2⟩ := hes
  rw [«merge_signals/3».eq_def]
  cases l2 with
  | nil =>
    cases l1 with
    | nil => exact ⟨.nil, ⟨[], rfl, by simp⟩, rfl⟩
    | cons a l1 =>
      have := reverse_atoms (a :: l1)
      simp only [atoms, List.map_cons, List.map_nil] at this ⊢
      simp only [cons_eq_nil, guard_ff, this]
      exact ⟨_, safe_of_sub h1 (fun x hx => List.mem_reverse.mp hx), rfl⟩
  | cons b l2 =>
    obtain ⟨r1, e1, s1⟩ := put_uniq_list l1 []
    obtain ⟨r2, e2, s2⟩ := put_uniq_list (b :: l2) r1
    simp only [atoms, List.map_nil] at e1
    have hall : ∀ x ∈ l1 ++ b :: l2, x ≠ "invalid_operation" ∧ x ≠ "division_by_zero" := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact h1 x h
      · exact h2 x h
    refine ⟨atoms r2, safe_of_sub hall ?_, ?_⟩
    · intro x hx
      rcases s2 x hx with h | h
      · rcases s1 x h with h | h
        · cases h
        · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
    · cases l1 <;> simp only [List.map_cons, List.map_nil] at e1 e2 ⊢ <;>
        simp only [e1, Lynx.Except.ok_bind] <;> exact e2

theorem overflow_irrel (r f : Term) :
    «overflow_result/2» r (ctxT f) = «overflow_result/2» r (ctxT .nil) := by
  unfold «overflow_result/2»
  dl_maps

theorem subnormal_irrel (u st f : Term) :
    «subnormal/3» u st (ctxT f) = «subnormal/3» u st (ctxT .nil) := by
  unfold «subnormal/3»
  dl_maps
  rw [etiny_spec f, etiny_spec .nil]

theorem el_irrel (a b u st f : Term) :
    «exponent_limits/5» a b (ctxT f) u st = «exponent_limits/5» a b (ctxT .nil) u st := by
  unfold «exponent_limits/5»
  dl_maps
  rw [etiny_spec f, etiny_spec .nil, subnormal_irrel u st f, overflow_irrel a f]

end DecimalLaws
