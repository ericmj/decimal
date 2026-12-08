module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx5
public import DecimalLaws.Strip

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`round/3` on a finite decimal reaches `dec s (roundM m s c e (-n)) (-n)` from
every good process dictionary and leaves it good (`round_writes`). It strips
the trailing zeros of the coefficient, which `roundM_strip` shows doesn't
change the model, and `do_round/5` then computes the model on the stripped
coefficient.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem ndig_mul (c k : Nat) (pos : 1 ≤ c) : ndig (c * 10 ^ k) = ndig c + k := by
  have lo := ndig_le c pos
  have hi := ndig_lt c
  have one := ndig_pos c
  have pk : 0 < 10 ^ k := Nat.pos_of_ne_zero (by simp)
  apply ndig_eq
  · exact Nat.le_trans pos (Nat.le_mul_of_pos_right _ pk)
  · have : ndig c + k - 1 = (ndig c - 1) + k := by omega
    rw [this, Nat.pow_add]
    exact Nat.mul_le_mul_right _ lo
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hi pk

theorem put_uniq_one (A : List String) (a : String) :
    «put_uniq/2» (atoms A) (.atom a) = .ok (atoms (if a ∈ A then A else a :: A)) := by
  rw [«put_uniq/2»]
  · simp only [member_atoms]
    by_cases h : a ∈ A <;> simp [h]
  all_goals (intros; contradiction)

theorem writes_ctx_get (D : Dispatcher) (body : Term → Result Term) (v : Term)
    (h : ∀ G, Writes (body (ctxF (atoms G))) v) :
    Writes (Elixir.Decimal.Context.«get/0» D >>= body) v := by
  intro env good k
  obtain ⟨G, hG⟩ := good
  rw [bind_assoc, ctx_get_bind, Result.get_continuation_apply, hG]
  exact h G env ⟨G, hG⟩ k

theorem rev0 : Erlang.lists.«reverse/1» (atoms []) = .ok (atoms []) := rfl

theorem rev1 (a : String) : Erlang.lists.«reverse/1» (atoms [a]) = .ok (atoms [a]) := rfl

theorem rev2 (a b : String) : Erlang.lists.«reverse/1» (atoms [a, b]) = .ok (atoms [b, a]) := rfl

theorem randAlso_f (r : Result Term) (b : Bool) :
    Result.andAlso (.ok (.atom "false")) r b = .ok (.atom "false") := rfl

theorem ne_nil_nil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok (.atom "false") := by
  simp [ne_atoms, boolT]

theorem round_writes (D D' : Dispatcher) (hD : D.inner = some D') (m : Mode) (s : Int) (c : Nat) (e n : Int)
    (hn1 : -6111 ≤ n) (hn2 : n ≤ 6176) (hfit : e + ndig c - 1 + n ≤ 33)
    (hR : roundM m s c e (-n) < 10 ^ 34) :
    Writes («round/3» D (dec s c e) (.integer n) (modeT m)) (dec s (roundM m s c e (-n)) (-n)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [«round/3», dec_keys_coef, Term.atom.injEq, String.reduceEq, imp_self, reduceCtorEq, dec_keys4,
    false_and, and_false]
  apply writes_ctx_get
  intro G
  simp only [Result.ofExcept_ok, rok_bind, Erlang.erlang.«-/1_integer», exponent_in_range_ok (-n) _ (by omega) (by omega),
    cmp_eq]
  by_cases c0 : c = 0
  · subst c0
    simp only [Int.natCast_zero, decide_true, boolT_true, Result.pure_eq_ok, dec_struct, roundM_zero]
    exact writes_ok _
  have hfit' : e + ndig c - 1 ≤ 6144 := by omega
  simp only [show decide ((c : Int) = 0) = false by simp; omega, boolT_false, dec_keys3, coef_length_nat,
    Result.ofExcept_ok, rok_bind, Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    quantize_ok (e + ndig c - 1) (-n) _ hfit' (by omega), ne_nil_nil, randAlso_f, rguard_ff, cmp_lt, strip_code]
  obtain ⟨R, sig, digits, hdr, hRv, hsig, hdig⟩ : ∃ (R : Nat) (sig : List String) (digits : Term),
      «do_round/5» (.integer s) (.integer (strip c e).1) (.integer (strip c e).2) (.integer (-n)) (modeT m) =
        .ok (.tuple #[dec s R (-n), atoms sig, digits]) ∧ R = roundM m s c e (-n) ∧
        (sig = [] ∨ sig = ["inexact", "rounded"]) ∧ DigitsArg R digits (ndig R) := by
    obtain ⟨k, hc, he', hpos⟩ := strip_spec c e (by omega)
    have hRs : roundM m s c e (-n) = roundM m s (strip c e).1 (strip c e).2 (-n) := by
      conv => lhs; rw [hc]
      rw [roundM_strip, he']
    rw [hRs]
    generalize (strip c e).1 = c' at hpos ⊢
    generalize (strip c e).2 = e'
    rcases Int.lt_trichotomy e' (-n) with lt | eq | gt
    · refine ⟨_, _, _, do_round_lt m s c' hpos e' (-n) lt, (roundM_lt m s c' e' (-n) lt).symm, ?_, ?_⟩
      · split <;> simp
      · exact Or.inl ⟨rfl, rfl⟩
    · subst eq
      refine ⟨c', [], _, do_round_eq m s c' (-n), ?_, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
      rw [roundM_le _ _ _ _ _ (by omega)]; simp
    · refine ⟨_, [], _, do_round_gt m s c' e' (-n) gt, (roundM_le m s c' e' (-n) (by omega)).symm, Or.inl rfl, ?_⟩
      exact Or.inr ⟨by rw [ndig_mul c' _ hpos], rfl⟩
  rw [hdr, ← hRv]
  rw [← hRv] at hR
  have hRn : ndig R ≤ 34 := by
    by_cases R0 : R = 0
    · subst R0; have : ndig 0 = 1 := by simp [ndig]
      omega
    · exact (lt_pow_iff R 34 (by omega)).mp hR
  simp only [Result.ofExcept_ok, rok_bind, isMember_bool, dec_keys3, coef_length_nat,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«-/2_integers»,
    quantize_ok (-n + ndig R - 1) (-n) _ (by omega) (by omega), isMember_nil_bool, rguard_tt]
  have hL : ∀ L : List String, (L = [] ∨ L = ["rounded"] ∨ L = ["inexact", "rounded"] ∨ L = ["rounded", "inexact"]) →
      Writes («context/5» D' (dec s R (-n)) (atoms L) (.atom "false") (ctxF (atoms G)) digits) (dec s R (-n)) := by
    intro L hL
    apply ctx5_writes D' s R (-n) L ?_ digits hdig hRn (by omega) (by omega) G
    rcases hL with rfl | rfl | rfl | rfl <;> simp [okSigs, okSig]
  by_cases hr : e < -n
  · rcases hsig with rfl | rfl
    all_goals
      simp only [hr, decide_true, Bool.not_true, boolT_false, rguard_ff, put_uniq_one, Result.ofExcept_ok, rok_bind,
        List.not_mem_nil, List.mem_cons, List.mem_singleton, String.reduceEq, or_true, or_false, ite_true, ite_false,
        rev1, rev2]
    · exact hL _ (by simp)
    · exact hL _ (by simp)
  · rcases hsig with rfl | rfl
    all_goals
      simp only [hr, decide_false, Bool.not_false, boolT_true, rguard_tt, Result.pure_eq_ok, rok_bind,
        Result.ofExcept_ok, rev0, rev2]
    · exact hL _ (by simp)
    · exact hL _ (by simp)

end DecimalLaws
