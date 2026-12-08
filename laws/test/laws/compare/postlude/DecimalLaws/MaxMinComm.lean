module

public import DecimalLaws.MaxMin

@[expose] public section

open Lynx

/-!
`Decimal.max/2` and `Decimal.min/2` are commutative on representable decimals,
as structs. Each picks an argument by the order of the values and, for equal
values, by sign and then exponent (`maxPick`, `minPick`, `max_pick_code`,
`min_pick_code`). Swapping the arguments flips the pick, except for equal
values with the same sign and exponent, whose coefficients are equal too
(`pick_comm`). `context/1` returns the pick as it is (`context1_rep`).
-/

namespace DecimalLaws

open Elixir.Decimal

/-- Whether `max/2` picks its first argument, given the order of the two values. -/
def maxPick (o : Ordering) (s1 s2 e1 e2 : Int) : Bool :=
  match o with
  | .lt => false
  | .gt => true
  | .eq => if s1 ≠ s2 then s1 = 1 else if s1 = 1 then e2 < e1 else e1 < e2

/-- Whether `min/2` picks its first argument, given the order of the two values. -/
def minPick (o : Ordering) (s1 s2 e1 e2 : Int) : Bool :=
  match o with
  | .lt => true
  | .gt => false
  | .eq => if s1 ≠ s2 then s1 = -1 else if s1 = 1 then e1 < e2 else e2 < e1

theorem max_pick_code (n : Nat) (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (c1 c2 : Nat) (e1 e2 : Int) :
    «max/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 2)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
        (if maxPick (icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
          (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)))) s1 s2 e1 e2 then dec s1 c1 e1 else dec s2 c2 e2) := by
  rw [ofTable_succ _ (n + 1), «max/2».eq_def]
  dsimp only [Dispatcher.step]
  cmp_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp only [ordAtom, Lynx.Result.ok_bind, maxPick]
  · rfl
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      simp only [Erlang.erlang.«/=/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«>/2_integers»,
        Erlang.erlang.«</2_integers», Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Int.reduceEq, Int.reduceNeg,
        ↓reduceIte, Term.«true», Term.«false»] <;>
      (try (by_cases h : e2 < e1 <;> simp [h])) <;>
      (try (by_cases h : e1 < e2 <;> simp [h])) <;> rfl
  · rfl

theorem min_pick_code (n : Nat) (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (c1 c2 : Nat) (e1 e2 : Int) :
    «min/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 2)) (dec s1 c1 e1) (dec s2 c2 e2) =
      «context/1» (Dispatcher.ofTable Erlang.program.fun_table (n + 1))
        (if minPick (icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
          (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)))) s1 s2 e1 e2 then dec s1 c1 e1 else dec s2 c2 e2) := by
  rw [ofTable_succ _ (n + 1), «min/2».eq_def]
  dsimp only [Dispatcher.step]
  cmp_maps
  simp only [compare_code _ _ (ofTable_inner _ n) s1 s2 hs1 hs2, Lynx.Result.ok_bind]
  generalize icmp _ _ = o
  cases o <;> simp only [ordAtom, Lynx.Result.ok_bind, minPick]
  · rfl
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      simp only [Erlang.erlang.«/=/2_integers», Erlang.erlang.«==/2_integers», Erlang.erlang.«>/2_integers»,
        Erlang.erlang.«</2_integers», Lynx.Result.ofExcept_ok, Lynx.Result.ok_bind, Int.reduceEq, Int.reduceNeg,
        ↓reduceIte, Term.«true», Term.«false»] <;>
      (try (by_cases h : e2 < e1 <;> simp [h])) <;>
      (try (by_cases h : e1 < e2 <;> simp [h])) <;> rfl
  · rfl

theorem icmp_of_lt {X Y : Int} (h : X < Y) : icmp X Y = .lt := by simp [icmp, h]

theorem icmp_of_gt {X Y : Int} (h : Y < X) : icmp X Y = .gt := by
  simp [icmp, show ¬X < Y by omega, show X ≠ Y by omega]

/-- Either pick of two decimals of equal value is the same struct both ways
round, since equal values with the same sign and exponent have the same
coefficient. -/
theorem pick_comm (pick : Ordering → Int → Int → Int → Int → Bool)
    (hlt : ∀ s1 s2 e1 e2, pick .lt s1 s2 e1 e2 = !pick .gt s2 s1 e2 e1)
    (s1 s2 : Int) (e1 e2 : Int)
    (heq : s1 ≠ s2 ∨ e1 ≠ e2 → pick .eq s1 s2 e1 e2 = !pick .eq s2 s1 e2 e1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (c1 c2 : Nat) :
    (if pick (icmp (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))
        (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)))) s1 s2 e1 e2 then dec s1 c1 e1 else dec s2 c2 e2) =
      (if pick (icmp (s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)))
        (s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)))) s2 s1 e2 e1 then dec s2 c2 e2 else dec s1 c1 e1) := by
  generalize hX : s1 * (c1 * ((10 ^ (e1 - e2).toNat : Nat) : Int)) = X
  generalize hY : s2 * (c2 * ((10 ^ (e2 - e1).toNat : Nat) : Int)) = Y
  have flip : ∀ (o : Ordering) (b : Bool) (a1 a2 : Term), (if pick o s1 s2 e1 e2 then a1 else a2) =
      (if b then a2 else a1) ↔ pick o s1 s2 e1 e2 = !b ∨ a1 = a2 := by
    intro o b a1 a2; cases pick o s1 s2 e1 e2 <;> cases b <;> simp [eq_comm]
  rw [flip]
  by_cases l : X < Y
  · left; rw [icmp_of_lt l, icmp_of_gt l, hlt]
  by_cases g : Y < X
  · left
    rw [icmp_of_gt g, icmp_of_lt g, hlt]
    simp
  have e : X = Y := by omega
  rw [show icmp X Y = .eq by simp [icmp, e], show icmp Y X = .eq by simp [icmp, e]]
  by_cases d : s1 ≠ s2 ∨ e1 ≠ e2
  · exact .inl (heq d)
  · right
    obtain ⟨rfl, rfl⟩ : s1 = s2 ∧ e1 = e2 := by omega
    simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hX hY
    have : c1 = c2 := by rcases hs1 with rfl | rfl <;> omega
    rw [this]

theorem maxPick_lt (s1 s2 e1 e2 : Int) : maxPick .lt s1 s2 e1 e2 = !maxPick .gt s2 s1 e2 e1 := rfl

theorem maxPick_eq (s1 s2 e1 e2 : Int) (h : s1 ≠ s2 ∨ e1 ≠ e2) (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) : maxPick .eq s1 s2 e1 e2 = !maxPick .eq s2 s1 e2 e1 := by
  simp only [maxPick]
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
    by_cases x : e1 < e2 <;> by_cases y : e2 < e1 <;> simp_all <;> omega

theorem minPick_lt (s1 s2 e1 e2 : Int) : minPick .lt s1 s2 e1 e2 = !minPick .gt s2 s1 e2 e1 := rfl

theorem minPick_eq (s1 s2 e1 e2 : Int) (h : s1 ≠ s2 ∨ e1 ≠ e2) (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) : minPick .eq s1 s2 e1 e2 = !minPick .eq s2 s1 e2 e1 := by
  simp only [minPick]
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
    by_cases x : e1 < e2 <;> by_cases y : e2 < e1 <;> simp_all <;> omega

theorem context1_ite (d : Dispatcher) (b : Bool) (s1 s2 : Int) (c1 c2 : Nat) (e1 e2 : Int)
    (lt1 : c1 < 10 ^ 34) (lo1 : -6176 ≤ e1) (hi1 : e1 ≤ 6111)
    (lt2 : c2 < 10 ^ 34) (lo2 : -6176 ≤ e2) (hi2 : e2 ≤ 6111) :
    Writes («context/1» d (if b then dec s1 c1 e1 else dec s2 c2 e2)) (if b then dec s1 c1 e1 else dec s2 c2 e2) := by
  cases b
  · exact context1_rep d s2 c2 e2 lt2 lo2 hi2
  · exact context1_rep d s1 c1 e1 lt1 lo1 hi1

open Elixir.Decimal.CompareLawsTest in
theorem max_commutative (x y : Term) (requires : «max_commutative:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «max_commutative:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  simp only [«max_commutative:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨s1, c1, e1, hs1, lt1, lo1, hi1, rfl⟩ := representable_spec requires.1
  obtain ⟨s2, c2, e2, hs2, lt2, lo2, hi2, rfl⟩ := representable_spec requires.2
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «max_commutative:ensures/2», decimal_tuple, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, max_pick_code n s1 s2 hs1 hs2, max_pick_code n s2 s1 hs2 hs1]
  apply writes_bind (context1_ite _ _ _ _ _ _ _ _ lt1 lo1 hi1 lt2 lo2 hi2)
  apply writes_bind (context1_ite _ _ _ _ _ _ _ _ lt2 lo2 hi2 lt1 lo1 hi1)
  rw [pick_comm maxPick maxPick_lt s1 s2 e1 e2 (fun h => maxPick_eq s1 s2 e1 e2 h hs1 hs2) hs1 hs2 c1 c2]
  simp only [Erlang.erlang.«==/2_self», Lynx.Result.ofExcept_ok]
  exact writes_ok _

open Elixir.Decimal.CompareLawsTest in
theorem min_commutative (x y : Term) (requires : «min_commutative:requires/2» x y = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «min_commutative:ensures/2» Erlang.program.fun_table depth x y) =
        Lynx.Outcome.ok Term.true := by
  simp only [«min_commutative:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨s1, c1, e1, hs1, lt1, lo1, hi1, rfl⟩ := representable_spec requires.1
  obtain ⟨s2, c2, e2, hs2, lt2, lo2, hi2, rfl⟩ := representable_spec requires.2
  refine ⟨2, fun depth hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «min_commutative:ensures/2», decimal_tuple, Lynx.Result.ofExcept_ok,
    Lynx.Result.ok_bind, min_pick_code n s1 s2 hs1 hs2, min_pick_code n s2 s1 hs2 hs1]
  apply writes_bind (context1_ite _ _ _ _ _ _ _ _ lt1 lo1 hi1 lt2 lo2 hi2)
  apply writes_bind (context1_ite _ _ _ _ _ _ _ _ lt2 lo2 hi2 lt1 lo1 hi1)
  rw [pick_comm minPick minPick_lt s1 s2 e1 e2 (fun h => minPick_eq s1 s2 e1 e2 h hs1 hs2) hs1 hs2 c1 c2]
  simp only [Erlang.erlang.«==/2_self», Lynx.Result.ofExcept_ok]
  exact writes_ok _

end DecimalLaws
