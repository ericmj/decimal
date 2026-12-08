module

public import Lynx
public import Elixir.Decimal
public import Elixir.Decimal.RoundLawsTest
public import Elixir.DecimalLaws
public import Erlang.program
public import DecimalLaws.Laws

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
The laws of `Decimal.round/3` about the sign and ties. `roundM` depends on the
sign only in `:floor` and `:ceiling` (`roundM_neg`, `roundM_floor`), and on an
exact tie, which leaves the remainder at half the unit, `incM` rounds up in
`:half_up`, down in `:half_down` and to the even quotient in `:half_even`.
-/

namespace DecimalLaws

open Elixir.Decimal.RoundLawsTest Elixir.DecimalLaws

theorem incM_neg (m : Mode) (hm : m ≠ .ceiling ∧ m ≠ .floor) (s : Int) (q ρ U : Nat) :
    incM m (-s) q ρ U = incM m s q ρ U := by
  cases m <;> simp_all [incM]

theorem roundM_neg (m : Mode) (hm : m ≠ .ceiling ∧ m ≠ .floor) (s : Int) (c : Nat) (e t : Int) :
    roundM m (-s) c e t = roundM m s c e t := by
  simp only [roundM, incM_neg m hm]

theorem incM_floor (s : Int) (q ρ U : Nat) : incM .floor s q ρ U = incM .ceiling (-s) q ρ U := by
  have h : (s = -1) ↔ (-s = 1) := by omega
  simp only [incM, h]

theorem roundM_floor (s : Int) (c : Nat) (e t : Int) :
    roundM .floor s c e t = roundM .ceiling (-s) c e t := by
  simp only [roundM, incM_floor]

theorem negated_tuple (s c e : Int) :
    «negated/1» (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.tuple #[.integer (-s), .integer c, .integer e]) := id rfl

theorem update_sign_dec (s c e s' : Int) :
    Erlang.maps.«update/3» (.atom "sign") (.integer s') (dec s c e) = .ok (dec s' c e) := by
  simp [Erlang.maps.«update/3», Term.mapPut, dec]

theorem negated_dec (s c e : Int) : «negated/1» (dec s c e) = .ok (dec (-s) c e) := by
  simp only [«negated/1», dec_keys_sign, Erlang.erlang.«-/1_integer», Lynx.Except.ok_bind, is_map_dec,
    guard_true, update_sign_dec]
  rfl

theorem mode_spec_sym (mode : Term)
    (h : (Except.ok (mode.isMember [.atom "down", .atom "up", .atom "half_up", .atom "half_down",
      .atom "half_even"]) : Except Exception Term) = .ok (.atom "true")) :
    ∃ m : Mode, mode = modeT m ∧ m ≠ .ceiling ∧ m ≠ .floor := by
  simp only [Except.ok.injEq] at h
  cases mode <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
      Term.Compare.compareStep] at h
  rename_i a
  by_cases a1 : a = "down"; · subst a1; exact ⟨.down, rfl, by decide, by decide⟩
  by_cases a2 : a = "up"; · subst a2; exact ⟨.up, rfl, by decide, by decide⟩
  by_cases a3 : a = "half_up"; · subst a3; exact ⟨.half_up, rfl, by decide, by decide⟩
  by_cases a4 : a = "half_down"; · subst a4; exact ⟨.half_down, rfl, by decide, by decide⟩
  obtain rfl := h a1 a2 a3 a4
  exact ⟨.half_even, rfl, by decide, by decide⟩

theorem mode_spec_ties (mode : Term)
    (h : (Except.ok (mode.isMember [.atom "half_up", .atom "half_down", .atom "half_even"]) :
      Except Exception Term) = .ok (.atom "true")) :
    ∃ m : Mode, mode = modeT m ∧ (m = .half_up ∨ m = .half_down ∨ m = .half_even) := by
  simp only [Except.ok.injEq] at h
  cases mode <;> simp [Term.isMember, Term.equalExact_eq_decide, Term.fuel, Term.compareExact,
      Term.Compare.compareStep] at h
  rename_i a
  by_cases a1 : a = "half_up"; · subst a1; exact ⟨.half_up, rfl, by simp⟩
  by_cases a2 : a = "half_down"; · subst a2; exact ⟨.half_down, rfl, by simp⟩
  obtain rfl := h a1 a2
  exact ⟨.half_even, rfl, by simp⟩

theorem round_symmetric (x n mode : Term)
    (requires : «round_symmetric:requires/3» x n mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «round_symmetric:ensures/3» Erlang.program.fun_table depth x n mode) =
        Lynx.Outcome.ok Term.true := by
  have r := requires
  simp only [«round_symmetric:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at r
  obtain ⟨s, c, e, k, rfl, rfl, -, -, -, -, h1, h2, hfit⟩ := roundable_spec x n r.1
  obtain ⟨m, rfl, hm⟩ := mode_spec_sym mode r.2
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «round_symmetric:ensures/3», negated_tuple, decimal_tuple, ofExcept_ok_bind,
    bind_assoc]
  apply writes_bind (round_first d m (-s) c e k h1 h2 hfit)
  apply writes_bind (round_first d m s c e k h1 h2 hfit)
  simp only [negated_dec, ofExcept_ok_bind, roundM_neg m hm, rok_bind, Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

theorem round_floor_ceiling (x n : Term)
    (requires : «round_floor_ceiling:requires/2» x n = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «round_floor_ceiling:ensures/2» Erlang.program.fun_table depth x n) =
        Lynx.Outcome.ok Term.true := by
  obtain ⟨s, c, e, k, rfl, rfl, -, -, -, -, h1, h2, hfit⟩ := roundable_spec x n requires
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «round_floor_ceiling:ensures/2», negated_tuple, decimal_tuple, ofExcept_ok_bind,
    bind_assoc]
  apply writes_bind (round_first d .floor s c e k h1 h2 hfit)
  apply writes_bind (round_first d .ceiling (-s) c e k h1 h2 hfit)
  simp only [negated_dec, Int.neg_neg, ofExcept_ok_bind, ← roundM_floor, rok_bind,
    Erlang.erlang.«==/2_self», Result.ofExcept_ok]
  exact writes_ok _

theorem dec_keys_coef1 (s c e : Int) : Term.getMapKeys [.atom "coef"] (dec s c e) = [.integer c] := id rfl

/-- What `tie_broken?/4` checks for a rounded value `A`, an exact value `B`, the
unit `U` and the coefficient `R` of the rounded decimal. -/
def tieB (m : Mode) (A B U : Int) (R : Nat) : Bool :=
  !decide (2 * ((A - B).natAbs : Int) = U) ||
    match m with
    | .half_up => decide ((B.natAbs : Int) < A.natAbs)
    | .half_down => decide ((A.natAbs : Int) < B.natAbs)
    | _ => decide ((R : Int) % 2 = 0)

theorem tie_eval (m : Mode) (hm : m = .half_up ∨ m = .half_down ∨ m = .half_even)
    (s1 e1 s2 c2 e2 n : Int) (R : Nat) (h : min e1 e2 ≤ -n) :
    «tie_broken?/4» (dec s1 R e1) (dec s2 c2 e2) (.integer n) (modeT m) =
      .ok (boolT (tieB m (s1 * R * 10 ^ (e1 - min e1 e2).toNat) (s2 * c2 * 10 ^ (e2 - min e1 e2).toNat)
        (10 ^ (-n - min e1 e2).toNat) R)) := by
  simp only [«tie_broken?/4», aligned_spec _ _ _ _ _ _ _ h, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«abs/1», Erlang.erlang.«*/2_integers», cmp_ne]
  generalize s1 * R * 10 ^ (e1 - min e1 e2).toNat = A
  generalize s2 * c2 * 10 ^ (e2 - min e1 e2).toNat = B
  generalize (10 : Int) ^ (-n - min e1 e2).toNat = U
  by_cases t : 2 * ((A - B).natAbs : Int) = U
  · rcases hm with rfl | rfl | rfl
    · simp [t, tieB, modeT, cmp_gt, boolT]
    · simp [t, tieB, modeT, cmp_lt, boolT]
    · simp [t, tieB, modeT, dec_keys_coef1, cmp_eq, boolT]
  · simp [t, tieB, boolT]

theorem round_ties (x n mode : Term)
    (requires : «round_ties:requires/3» x n mode = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.sequential (Lynx.apply «round_ties:ensures/3» Erlang.program.fun_table depth x n mode) =
        Lynx.Outcome.ok Term.true := by
  have r := requires
  simp only [«round_ties:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at r
  obtain ⟨s, c, e, k, rfl, rfl, hs, -, -, -, h1, h2, hfit⟩ := roundable_spec x n r.1
  obtain ⟨m, rfl, hm⟩ := mode_spec_ties mode r.2
  refine ⟨1, fun depth hd => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
  apply seq_writes
  simp only [Lynx.apply_eq, «round_ties:ensures/3», decimal_tuple, ofExcept_ok_bind, bind_assoc]
  apply writes_bind (round_first d m s c e k h1 h2 hfit)
  rw [tie_eval m hm _ _ _ _ _ _ _ (Int.min_le_left _ _)]
  suffices hv : tieB m (s * (roundM m s c e (-k) : Nat) * 10 ^ (-k - min (-k) e).toNat)
      (s * (c : Int) * 10 ^ (e - min (-k) e).toNat) (10 ^ (-k - min (-k) e).toNat) (roundM m s c e (-k)) = true by
    simp only [hv, boolT_true, Result.ofExcept_ok]
    exact writes_ok _
  by_cases h : -k ≤ e
  · rw [show min (-k) e = -k by omega, roundM_le _ _ _ _ _ h]
    simp [tieB, Int.mul_assoc]
  · rw [show min (-k) e = e by omega]
    have hlt : c % 10 ^ (-k - e).toNat < 10 ^ (-k - e).toNat := Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))
    have cast : ((10 : Int) ^ (-k - e).toNat) = ((10 ^ (-k - e).toNat : Nat) : Int) := by simp
    have hR := roundM_lt m s c e (-k) (by omega)
    have split := roundM_lt_split m s c e (-k) (by omega)
    simp only [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one, cast, Int.mul_assoc, ← Int.natCast_mul]
    generalize hb : incM m s (c / 10 ^ (-k - e).toNat) (c % 10 ^ (-k - e).toNat) (10 ^ (-k - e).toNat) = b
      at split hR
    generalize roundM m s c e (-k) * 10 ^ (-k - e).toNat = Y at split ⊢
    generalize roundM m s c e (-k) = R at hR ⊢
    generalize c / 10 ^ (-k - e).toNat = q at hR hb
    generalize c % 10 ^ (-k - e).toNat = ρ at split hlt hb ⊢
    generalize 10 ^ (-k - e).toNat = U at split hlt hb ⊢
    rcases hm with rfl | rfl | rfl <;> simp only [incM] at hb <;>
      rcases hs with rfl | rfl <;> rcases split with ⟨rfl, hr⟩ | ⟨rfl, hr, hp⟩ <;>
      simp [tieB] at hb hR ⊢ <;> omega

end DecimalLaws
