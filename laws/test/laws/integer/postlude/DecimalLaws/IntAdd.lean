module

public import DecimalLaws.IntOps

@[expose] public section

open Lynx

/-!
`Decimal.add/2` and `Decimal.sub/2` on integers below `10 ^ 33` in magnitude.
`add/2` converts both with `new/1` and calls itself on the structs `newT`, all
at exponent zero: two zeros give a zero, one zero gives the other operand from
`add_zero/3`, and otherwise `add_coefs/6` gives the exact sum. `context/4`
returns each as it is (`add_new_writes`), and `to_integer/1` reads back the
sum (`to_integer_addR`). `sub/2` converts both, flips the second sign with
`Map.update`, and calls `add/2` (`sub_new_code`).
-/

namespace DecimalLaws

open Elixir.Decimal

theorem add_zero_new (D : Dispatcher) (zs s : Int) (c : Nat) (F : Term) :
    «add_zero/3» D (newT zs 0) (newT s c) (ctxF F) = «context/4» D (newT s c) .nil (.atom "false") (ctxF F) := by
  rw [«add_zero/3»]
  dl_maps
  simp only [Int.natCast_zero, Erlang.erlang.«>=/2_integers», Result.ofExcept_ok, rok_bind]
  rfl

/-- What `add/2` returns for the structs `new/1` builds from two integers. -/
def addR (s1 : Int) (c1 : Nat) (s2 : Int) (c2 : Nat) : Term :=
  if c1 = 0 ∧ c2 = 0 then dec (addSignM s1 s2 0) 0 0
  else if c1 = 0 then newT s2 c2
  else if c2 = 0 then newT s1 c1
  else dec (addSignM s1 s2 (s1 * c1 + s2 * c2)) (s1 * c1 + s2 * c2).natAbs 0

theorem add_new_writes (D D' : Dispatcher) (hD : D.inner = some D') (s1 s2 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (c1 c2 : Nat) (h1 : c1 < 10 ^ 33) (h2 : c2 < 10 ^ 33) :
    Writes («add/2» D (newT s1 c1) (newT s2 c2)) (addR s1 c1 s2 c2) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [«add/2»]
  dl_maps
  apply writes_ctx_get
  intro G
  simp only [cmp_eq, Result.ofExcept_ok, rand_bool, rok_bind]
  unfold addR
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2
    simp only [Int.natCast_zero, decide_true, Bool.and_self, boolT_true, add_sign_ok, Result.ofExcept_ok,
      rok_bind, min_int, Result.pure_eq_ok, and_self, ↓reduceIte, Int.min_self]
    erw [ctx4_dec_zero]
    exact writes_ok _
  · subst z1
    simp only [Int.natCast_zero, decide_true, Bool.true_and, z2, show ((c2 : Int) = 0) = False from by simp [z2],
      decide_false, boolT_false, boolT_true, and_false, ↓reduceIte, add_zero_new,
      ctx4_new _ _ _ _ (show (c2 : Int) < 10 ^ 34 by omega)]
    exact writes_ok _
  · subst z2
    simp only [Int.natCast_zero, decide_true, z1, show ((c1 : Int) = 0) = False from by simp [z1],
      decide_false, boolT_false, boolT_true, Bool.false_and, and_true, ↓reduceIte, add_zero_new, ctx4_new _ _ _ _ (show (c1 : Int) < 10 ^ 34 by omega)]
    exact writes_ok _
  · simp only [z1, z2, show ((c1 : Int) = 0) = False from by simp [z1], show ((c2 : Int) = 0) = False from by
      simp [z2], decide_false, decide_true, boolT_false, boolT_true, Bool.false_and, and_false,
      ↓reduceIte, add_coefs_ok]
    have : ((s1 * (c1 : Int) + s2 * c2).natAbs : Int) < 10 ^ 34 := by
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    rw [ctx4_dec _ _ _ _ this]
    exact writes_ok _

theorem to_integer_addR (s1 s2 : Int) (c1 c2 : Nat) :
    «to_integer/1» (addR s1 c1 s2 c2) = .ok (.integer (s1 * c1 + s2 * c2)) := by
  unfold addR
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0
  · subst z1 z2; simp [to_integer_dec]
  · subst z1; simp [z2, to_integer_newT]
  · subst z2; simp [z1, to_integer_newT]
  · simp only [z1, z2, and_self, ↓reduceIte, to_integer_dec, Except.ok.injEq, Term.integer.injEq]
    unfold addSignM
    generalize s1 * (c1 : Int) + s2 * c2 = x
    by_cases p : 0 < x
    · simp [p]; omega
    · by_cases q : x < 0
      · simp [p, q]; omega
      · have : x = 0 := by omega
        subst this; simp

theorem add_int_code (n : Nat) (a b : Int) :
    «add/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (.integer a) (.integer b) =
      «add/2» (Dispatcher.ofTable Erlang.program.fun_table n) (newT (sgn a) a.natAbs) (newT (sgn b) b.natAbs) := by
  rw [ofTable_succ, «add/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [decimal_int, Result.ofExcept_ok, rok_bind]

theorem sub_int_code (n : Nat) (a b : Int) :
    «sub/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (.integer a) (.integer b) =
      «sub/2» (Dispatcher.ofTable Erlang.program.fun_table n) (newT (sgn a) a.natAbs) (newT (sgn b) b.natAbs) := by
  rw [ofTable_succ, «sub/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [decimal_int, Result.ofExcept_ok, rok_bind]

theorem sub_new_code (n : Nat) (s1 s2 : Int) (c1 c2 : Nat) :
    «sub/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (newT s1 c1) (newT s2 c2) =
      «add/2» (Dispatcher.ofTable Erlang.program.fun_table n) (newT s1 c1) (newT (-s2) c2) := by
  rw [ofTable_succ, «sub/2».eq_def]
  dsimp only [Dispatcher.step]
  dl_maps
  simp only [Erlang.erlang.«-/1_integer», Result.ofExcept_ok, rok_bind, Erlang.erlang.«is_map/1», Term.«true»,
    rguard_true]
  simp only [Erlang.maps.«update/3», Term.mapPut, List.find?_cons, Term.equalExact_eq_decide,
    Term.compareExact_atoms, Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Result.ofExcept_ok, rok_bind]

theorem abs_lt_spec (i : Int)
    (h : (do
      let x ← Erlang.erlang.«abs/1» (.integer i)
      Erlang.erlang.«</2» x (Lynx.Term.integer 1000000000000000000000000000000000)) = .ok Term.true) :
    i.natAbs < 10 ^ 33 := by
  simp only [Erlang.erlang.«abs/1», Lynx.Except.ok_bind, Erlang.erlang.«</2_integers»] at h
  by_cases q : ((i.natAbs : Int)) < 1000000000000000000000000000000000
  · omega
  · simp [q] at h

open Elixir.Decimal.IntegerLawsTest in
theorem add_integers (a b : Term)
    (requires : «add_integers:requires/2» a b = Except.ok Lynx.Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «add_integers:ensures/2» Erlang.program.fun_table depth a b) =
        Lynx.Outcome.ok Lynx.Term.true := by
  simp only [«add_integers:requires/2», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨ha, hb⟩, hla⟩, hlb⟩ := requires
  obtain ⟨i, rfl⟩ := is_integer_spec ha
  obtain ⟨j, rfl⟩ := is_integer_spec hb
  have li := abs_lt_spec i hla
  have lj := abs_lt_spec j hlb
  have hnj : -sgn j = 1 ∨ -sgn j = -1 := by rcases sgn_cases' j with h | h <;> rw [h] <;> simp
  refine ⟨3, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 3 := ⟨depth - 3, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «add_integers:ensures/2»]
  rw [show n + 3 = (n + 1) + 1 + 1 from rfl, add_int_code]
  apply writes_bind (add_new_writes _ _ (ofTable_inner _ (n + 1)) _ _ (sgn_cases' i) (sgn_cases' j) _ _ li lj)
  simp only [to_integer_addR, sgn_mul_natAbs, Result.ofExcept_ok, rok_bind,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«==/2_self», sub_int_code, sub_new_code]
  apply writes_bind (add_new_writes _ _ (ofTable_inner _ n) _ _ (sgn_cases' i) hnj _ _ li lj)
  simp only [to_integer_addR,
    sgn_mul_natAbs, Result.ofExcept_ok, rok_bind, Erlang.erlang.«-/2_integers», Int.neg_mul,
    ← Int.sub_eq_add_neg, Erlang.erlang.«==/2_self»]
  exact writes_ok _

end DecimalLaws
