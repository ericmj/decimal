module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.Digits
public import DecimalLaws.FloatBase

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)
open Lynx.Term.Bitstring

namespace DecimalLaws

theorem bd_decode_acc (l : List Bool) (acc : Nat) :
    l.foldl (fun value bit => value * 2 + if bit then 1 else 0) acc =
      acc * 2 ^ l.length + l.foldl (fun value bit => value * 2 + if bit then 1 else 0) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 2 + _)]
    simp only [Nat.pow_succ]
    generalize 2 ^ l.length = P
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 P, Nat.add_assoc, Nat.zero_mul, Nat.zero_add]

theorem bd_decode_append (a b : List Bool) :
    decodeInteger (a ++ b) false = decodeInteger a false * 2 ^ b.length + decodeInteger b false := by
  simp only [decodeInteger, Bool.false_eq_true, ite_false, List.foldl_append]
  rw [bd_decode_acc]

theorem bd_match64 (L : List Bool) (hL : L.length = 64) : matchInteger (ofBits L) (Term.integer 64) 1 false false =
      some (.integer (decodeInteger L false), ofBits []) := by
    have := matchInteger_take L 64 (by omega)
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)] at this
    exact this

theorem bd_float_match (sb ex t : Int) (h1 : 0 ≤ sb) (h1' : sb < 2) (h2 : 0 ≤ ex) (h2' : ex < 2047)
    (h3 : 0 ≤ t) :
    matchFloat (ofBits (integerBits sb 1 false ++ (integerBits ex 11 false ++ integerBits t 52 false))) 64 false =
      some (.float ⟨decide (sb = 1), ⟨ex.toNat, by omega⟩, ⟨t.toNat % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩,
        ofBits []) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h2
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h3
  unfold matchFloat
  rw [bd_match64 _ (by simp)]
  simp only [bd_decode_append, decodeInteger_integerBits, integerBits_length, List.length_append]
  have ha : a < 2 := by omega
  have hb : b < 2047 := by omega
  have e1 : (a % 2 ^ 1 * 2 ^ (11 + 52) + (b % 2 ^ 11 * 2 ^ 52 + c % 2 ^ 52)) / 2 ^ 52 % 2048 = b := by
    omega
  have e2 : (a % 2 ^ 1 * 2 ^ (11 + 52) + (b % 2 ^ 11 * 2 ^ 52 + c % 2 ^ 52)) / 2 ^ 63 = a := by
    omega
  have e3 : (a % 2 ^ 1 * 2 ^ (11 + 52) + (b % 2 ^ 11 * 2 ^ 52 + c % 2 ^ 52)) % 2 ^ 52 = c % 2 ^ 52 := by
    omega
  generalize a % 2 ^ 1 * 2 ^ (11 + 52) + (b % 2 ^ 11 * 2 ^ 52 + c % 2 ^ 52) = V at e1 e2 e3 ⊢
  rw [ite_eq_right (by decide)]
  show Option.bind _ _ = _
  rw [Option.bind_some]
  simp only [Int.toNat_natCast]
  rw [dite_eq_left (by rw [e1]; exact hb)]
  simp only [Option.some.injEq, Prod.mk.injEq, Term.float.injEq, FiniteFloat.mk.injEq, e1, e2,
    e3, and_true]
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rfl

def bd_tmp (N D : Nat) : Nat :=
  if D < 2 * (N % D) then N / D + 1 else if 2 * (N % D) < D then N / D
  else if N / D % 2 = 1 then N / D + 1 else N / D

theorem bd_bind_eq {α β : Type} {x : Except Exception α} {a : α} (h : x = .ok a) (f : α → Except Exception β) :
    (x >>= f) = f a := by
  subst h; rfl

theorem bd_ok_bind {α β : Type} (a : α) (f : α → Except Exception β) : (Except.ok a >>= f) = f a := rfl

theorem bd_pure {α : Type} (a : α) : (pure a : Except Exception α) = .ok a := rfl

theorem bd_seg1 (v : Int) : integerSegment (.integer v) (.integer 1) 1 false =
    .ok (ofBits (integerBits v 1 false)) := integerSegment_bits v 1

theorem bd_seg11 (v : Int) : integerSegment (.integer v) (.integer 11) 1 false =
    .ok (ofBits (integerBits v 11 false)) := integerSegment_bits v 11

theorem bd_seg52 (v : Int) : integerSegment (.integer v) (.integer 52) 1 false =
    .ok (ofBits (integerBits v 52 false)) := integerSegment_bits v 52

theorem bd_ok_bind' {α β : Type} (a : α) (f : α → Except Exception β) : Except.bind (.ok a) f = f a := rfl

theorem bd_code (s : Int) (hs : s = 1 ∨ s = -1) (N Dn : Nat) (E : Int) (hD : 1 ≤ Dn)
    (h1 : 2 ^ 52 ≤ bd_tmp N Dn) (h2 : bd_tmp N Dn ≤ 2 ^ 53) (elo : -1022 ≤ E)
    (ehi : (if bd_tmp N Dn < 2 ^ 53 then E else E + 1) ≤ 1023) :
    ∃ v : FiniteFloat,
      Elixir.Decimal.«decimal_to_float/4» (.integer s) (.integer N) (.integer Dn) (.integer E) =
        .ok (.float v) ∧ v.negative = decide (s = -1) ∧
        (v.exponent.val : Int) = (if bd_tmp N Dn < 2 ^ 53 then E else E + 1) + 1023 ∧
        v.fraction.val = (bd_tmp N Dn - 2 ^ 52) % 2 ^ 52 := by
  have hdiv : Erlang.erlang.«div/2» (.integer N) (.integer Dn) = .ok (.integer ((N / Dn : Nat) : Int)) := by
    rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by omega), Int.natCast_ediv]
  have hrem : Erlang.erlang.«rem/2» (.integer N) (.integer Dn) = .ok (.integer ((N % Dn : Nat) : Int)) := by
    rw [Erlang.erlang.«rem/2_nonneg» _ _ (by omega) (by omega), Int.natCast_emod]
  have hbsl : Erlang.erlang.«bsl/2» (.integer ((N % Dn : Nat) : Int)) (.integer 1) =
      .ok (.integer ((2 * (N % Dn) : Nat) : Int)) := by
    simp [Erlang.erlang.«bsl/2», Int.shiftLeft_eq]; omega
  simp only [Elixir.Decimal.«decimal_to_float/4», hdiv, hrem, bd_ok_bind]
  rw [bd_bind_eq (a := .integer ((bd_tmp N Dn : Nat) : Int))]
  rotate_left
  · simp only [hbsl, bd_ok_bind, gt_int, lt_int, guard_tb, band_one, eqx_int, bd_pure, add_int,
      Lynx.Except.tryWith_ok]
    unfold bd_tmp
    repeat' split
    all_goals first | rfl | (simp only [Nat.cast_add, Nat.cast_one]; done) | omega
  generalize bd_tmp N Dn = T at *
  simp only [Erlang.erlang.«==/2_integers», sub_int, lt_int, add_int, bd_ok_bind, bd_pure]
  have hc : ((↑T - 4503599627370496 : Int) < 4503599627370496) ↔ T < 2 ^ 53 := by omega
  simp only [hc]
  have hs1 : ¬((1 : Int) = -1) := by decide
  rcases hs with rfl | rfl <;> by_cases hlt : T < 2 ^ 53 <;>
    simp only [hlt, hs1, ite_true, ite_false, tb_true, tb_false, Term.true, Term.false, bd_seg1, bd_seg11,
      bd_seg52, bd_ok_bind', bd_ok_bind, append_bits, add_int] at ehi ⊢ <;>
    rw [bd_float_match _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)] <;>
    simp only [extract_some, matchEnd_bits, List.length_nil, beq_self_eq_true] <;>
    refine ⟨_, rfl, rfl, ?_, ?_⟩
  all_goals first
    | (show ((E + 1023).toNat : Int) = _; omega)
    | (show ((E + 1 + 1023).toNat : Int) = _; omega)
    | (show ((T : Int) - 4503599627370496).toNat % 2 ^ 52 = _; omega)

theorem bd_lt_iff (A B C D u : Rat) (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) :
    A / C * u < B / D * u ↔ A * D < B * C := by
  rw [Rat.mul_lt_mul_right hu, Rat.div_lt_iff hC, show B / D * C = B * C / D by grind, Rat.lt_div_iff hD]

theorem bd_eq_iff (A B C D u : Rat) (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) :
    A / C * u = B / D * u ↔ A * D = B * C := by
  have hC' : C ≠ 0 := fun h => by rw [h] at hC; exact Rat.lt_irrefl hC
  have hD' : D ≠ 0 := fun h => by rw [h] at hD; exact Rat.lt_irrefl hD
  have hu' : u ≠ 0 := fun h => by rw [h] at hu; exact Rat.lt_irrefl hu
  constructor
  · intro h
    grind
  · intro h
    grind

theorem bd_scale (A C u : Rat) : A / C * (u * 2) = A * 2 / C * u := by grind


theorem bd_round (N Dn : Nat) (hD : 1 ≤ Dn) :
    (2 * (bd_tmp N Dn * Dn) < 2 * N + Dn ∨ (2 * (bd_tmp N Dn * Dn) = 2 * N + Dn ∧ bd_tmp N Dn % 2 = 0)) ∧
    (2 * N < 2 * (bd_tmp N Dn * Dn) + Dn ∨ (2 * N = 2 * (bd_tmp N Dn * Dn) + Dn ∧ bd_tmp N Dn % 2 = 0)) ∧
    (bd_tmp N Dn = N / Dn ∨ bd_tmp N Dn = N / Dn + 1) := by
  have hN : N / Dn * Dn + N % Dn = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N Dn
  have hr : N % Dn < Dn := Nat.mod_lt _ (by omega)
  have hs : (N / Dn + 1) * Dn = N / Dn * Dn + Dn := Nat.succ_mul _ _
  unfold bd_tmp
  generalize N / Dn = q at *
  generalize N % Dn = r at *
  repeat' split
  all_goals omega

theorem bd_bounds (N Dn : Nat) (hD : 1 ≤ Dn) (lo : Dn * 2 ^ 52 ≤ N) (hi : N < Dn * 2 ^ 53) :
    2 ^ 52 ≤ N / Dn ∧ N / Dn < 2 ^ 53 := by
  constructor
  · exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact lo)
  · exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; exact hi)


theorem bd_n1 (M Dn N : Nat) (hM : 1 ≤ M) (h : 2 * (M * Dn) < 2 * N + Dn) : (2 * M - 1) * Dn < N * 2 := by
  have e : (2 * M - 1) * Dn + Dn = 2 * (M * Dn) := by
    rw [← Nat.succ_mul, show (2 * M - 1).succ = 2 * M by omega, Nat.mul_assoc]
  omega

theorem bd_n2 (M Dn N : Nat) (hM : 1 ≤ M) (h : 2 * (M * Dn) = 2 * N + Dn) : (2 * M - 1) * Dn = N * 2 := by
  have e : (2 * M - 1) * Dn + Dn = 2 * (M * Dn) := by
    rw [← Nat.succ_mul, show (2 * M - 1).succ = 2 * M by omega, Nat.mul_assoc]
  omega

theorem bd_n3 (M Dn N : Nat) (h : 2 * N < 2 * (M * Dn) + Dn) : N * 2 < (2 * M + 1) * Dn := by
  rw [Nat.succ_mul, Nat.mul_assoc]; omega

theorem bd_n4 (M Dn N : Nat) (h : 2 * N = 2 * (M * Dn) + Dn) : N * 2 = (2 * M + 1) * Dn := by
  rw [Nat.succ_mul, Nat.mul_assoc]; omega

theorem bd_n5 (M Dn N : Nat) (hM : 1 ≤ M) (hD : 1 ≤ Dn) (h : M * Dn ≤ N) : (4 * M - 1) * Dn < N * 4 := by
  have e : (4 * M - 1) * Dn + Dn = 4 * (M * Dn) := by
    rw [← Nat.succ_mul, show (4 * M - 1).succ = 4 * M by omega, Nat.mul_assoc]
  omega

theorem bd_n6 (M Dn N : Nat) (hM : 1 ≤ M) (h : 4 * (M * Dn) < 2 * N + Dn) : (4 * M - 1) * 2 * Dn < N * 4 := by
  have e : (4 * M - 1) * Dn + Dn = 4 * (M * Dn) := by
    rw [← Nat.succ_mul, show (4 * M - 1).succ = 4 * M by omega, Nat.mul_assoc]
  rw [Nat.mul_comm (4 * M - 1) 2, Nat.mul_assoc 2]; omega

theorem bd_n7 (M Dn N : Nat) (hM : 1 ≤ M) (h : 4 * (M * Dn) = 2 * N + Dn) : (4 * M - 1) * 2 * Dn = N * 4 := by
  have e : (4 * M - 1) * Dn + Dn = 4 * (M * Dn) := by
    rw [← Nat.succ_mul, show (4 * M - 1).succ = 4 * M by omega, Nat.mul_assoc]
  rw [Nat.mul_comm (4 * M - 1) 2, Nat.mul_assoc 2]; omega

theorem bd_n8 (M Dn N : Nat) (h : N < 2 * (M * Dn)) : N * 2 < (2 * M + 1) * 2 * Dn := by
  have e : (2 * M + 1) * Dn = 2 * (M * Dn) + Dn := by rw [Nat.succ_mul, Nat.mul_assoc]
  rw [Nat.mul_comm (2 * M + 1) 2, Nat.mul_assoc 2, e]; omega

theorem bd_c53 (Dn : Nat) : Dn * 2 ^ 53 = 2 * (2 ^ 52 * Dn) := by omega

theorem bd_mid (N Dn T : Nat) (E : Int) (v : FiniteFloat) (hD : 1 ≤ Dn) (lo : Dn * 2 ^ 52 ≤ N)
    (hi : N < Dn * 2 ^ 53) (hT1 : 2 ^ 52 ≤ T) (hT2 : T ≤ 2 ^ 53) (elo : -1022 ≤ E)
    (r1 : 2 * (T * Dn) < 2 * N + Dn ∨ (2 * (T * Dn) = 2 * N + Dn ∧ T % 2 = 0))
    (r2 : 2 * N < 2 * (T * Dn) + Dn ∨ (2 * N = 2 * (T * Dn) + Dn ∧ T % 2 = 0))
    (hexp : (v.exponent.val : Int) = (if T < 2 ^ 53 then E else E + 1) + 1023)
    (hfr : v.fraction.val = (T - 2 ^ 52) % 2 ^ 52) :
    Mid ((N : Rat) / Dn * (2 : Rat) ^ (E - 52)) v := by
  have hu : (0 : Rat) < (2 : Rat) ^ (E - 52) := Rat.zpow_pos (by decide)
  have hDr : (0 : Rat) < (Dn : Rat) := by exact_mod_cast (show 0 < Dn by omega)
  have h2 : (0 : Rat) < 2 := by decide
  have h4 : (0 : Rat) < 4 := by decide
  unfold Mid flo fhi fulp fmant
  generalize hMdef : 2 ^ 52 + v.fraction.val = M
  have hM1 : 1 ≤ M := by omega
  by_cases hlt : T < 2 ^ 53
  · simp only [hlt, ite_true] at hexp
    obtain rfl : M = T := by omega
    have he : (v.exponent.val : Int) - 1075 = E - 52 := by omega
    have hne : v.exponent.val ≠ 0 := by omega
    rw [he]
    refine ⟨hne, ?_, ?_⟩
    · split
      · rename_i hq
        left
        rw [bd_lt_iff _ _ _ _ _ h4 hDr hu]
        have hM : M = 2 ^ 52 := by omega
        have hMD : M * Dn ≤ N := by rw [hM, Nat.mul_comm]; exact lo
        exact_mod_cast bd_n5 M Dn N hM1 hD hMD
      · rcases r1 with r | ⟨r, ev⟩
        · left
          rw [bd_lt_iff _ _ _ _ _ h2 hDr hu]
          exact_mod_cast bd_n1 M Dn N hM1 r
        · right
          refine ⟨?_, ev⟩
          rw [bd_eq_iff _ _ _ _ _ h2 hDr hu]
          exact_mod_cast bd_n2 M Dn N hM1 r
    · rcases r2 with r | ⟨r, ev⟩
      · left
        rw [bd_lt_iff _ _ _ _ _ hDr h2 hu]
        exact_mod_cast bd_n3 M Dn N r
      · right
        refine ⟨?_, ev⟩
        rw [bd_eq_iff _ _ _ _ _ hDr h2 hu]
        exact_mod_cast bd_n4 M Dn N r
  · simp only [hlt, ite_false] at hexp
    have hM : M = 2 ^ 52 := by omega
    have hT : T = 2 * M := by omega
    have he : (v.exponent.val : Int) - 1075 = (E - 52) + 1 := by omega
    have hc : v.fraction.val = 0 ∧ 1 < v.exponent.val := by omega
    have hne : v.exponent.val ≠ 0 := by omega
    have ev : M % 2 = 0 := by omega
    have hTD : T * Dn = 2 * (M * Dn) := by rw [hT, Nat.mul_assoc]
    have hi' : N < 2 * (M * Dn) := by rw [hM, ← bd_c53]; exact hi
    simp only [hc.1, hc.2, and_self, ite_true]
    rw [ he, Rat.zpow_add_one (by decide), bd_scale, bd_scale]
    refine ⟨hne, ?_, ?_⟩
    · rcases r1 with r | ⟨r, _⟩
      · left
        rw [bd_lt_iff _ _ _ _ _ h4 hDr hu]
        rw [hTD, ← Nat.mul_assoc] at r
        exact_mod_cast bd_n6 M Dn N hM1 r
      · right
        refine ⟨?_, ev⟩
        rw [bd_eq_iff _ _ _ _ _ h4 hDr hu]
        rw [hTD, ← Nat.mul_assoc] at r
        exact_mod_cast bd_n7 M Dn N hM1 r
    · left
      rw [bd_lt_iff _ _ _ _ _ hDr h2 hu]
      exact_mod_cast bd_n8 M Dn N hi'

theorem bd_top (N Dn : Nat) (h : 2 * N < (2 ^ 54 - 1) * Dn)
    (r : 2 * (2 ^ 53 * Dn) < 2 * N + Dn ∨ (2 * (2 ^ 53 * Dn) = 2 * N + Dn ∧ (2 ^ 53 : Nat) % 2 = 0)) :
    False := by
  omega

theorem build_code (s : Int) (hs : s = 1 ∨ s = -1) (N Dn : Nat) (E : Int) (hD : 1 ≤ Dn)
    (lo : Dn * 2 ^ 52 ≤ N) (hi : N < Dn * 2 ^ 53) (elo : -1022 ≤ E) (ehi : E ≤ 1023)
    (top : E = 1023 → 2 * N < (2 ^ 54 - 1) * Dn) :
    ∃ v : FiniteFloat,
      Elixir.Decimal.«decimal_to_float/4» (.integer s) (.integer N) (.integer Dn) (.integer E) =
        .ok (.float v) ∧ v.negative = decide (s = -1) ∧
        Mid ((N : Rat) / Dn * (2 : Rat) ^ (E - 52)) v := by
  have hb := bd_bounds N Dn hD lo hi
  obtain ⟨r1, r2, r3⟩ := bd_round N Dn hD
  have hT1 : 2 ^ 52 ≤ bd_tmp N Dn := by
    rcases r3 with h | h <;> rw [h]
    · exact hb.1
    · exact Nat.le_succ_of_le hb.1
  have hT2 : bd_tmp N Dn ≤ 2 ^ 53 := by
    rcases r3 with h | h <;> rw [h]
    · exact Nat.le_of_lt hb.2
    · exact hb.2
  have ehi' : (if bd_tmp N Dn < 2 ^ 53 then E else E + 1) ≤ 1023 := by
    split
    · exact ehi
    · rename_i hlt
      have hT : bd_tmp N Dn = 2 ^ 53 := Nat.le_antisymm hT2 (Nat.not_lt.1 hlt)
      have hne : E ≠ 1023 := fun hE => bd_top N Dn (top hE) (by rw [hT] at r1; exact r1)
      omega
  obtain ⟨v, hv, hneg, hexp, hfr⟩ := bd_code s hs N Dn E hD hT1 hT2 elo ehi'
  exact ⟨v, hv, hneg, bd_mid N Dn _ E v hD lo hi hT1 hT2 elo r1 r2 hexp hfr⟩

end DecimalLaws
