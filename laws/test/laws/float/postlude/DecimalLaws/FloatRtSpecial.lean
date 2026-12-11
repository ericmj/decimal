module

public import Lynx
public import DecimalLaws.FloatBase
public import DecimalLaws.FloatRtMath

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)

namespace DecimalLaws

set_option exponentiation.threshold 1100

/-- `candidateDigits` with the round trip of each candidate given by `ok`. -/
def rs_cw (ok : Nat → Bool) (positive : FiniteFloat) (exponent : Int) (count : Nat) :
    Option (Nat × Int) :=
  let shift := exponent - count + 1
  let scaled := positive.magnitude / Lynx.Conversions.powerOfTen shift
  let lower := scaled.floor.toNat
  let candidates := [lower, lower + 1].filter fun digits => digits ≠ 0 && ok digits
  match candidates with
  | [digits] => some (digits, shift)
  | [low, high] => some (if Lynx.Conversions.nearer scaled low high then low else high, shift)
  | _ => none

theorem rs_cw_eq (ok : Nat → Bool) (p : FiniteFloat) (e : Int) (c lo : Nat)
    (hlo : (p.magnitude / Lynx.Conversions.powerOfTen (e - c + 1)).floor.toNat = lo)
    (h0 : (FiniteFloat.ofScientific false lo (e - c + 1) == some p) = ok lo)
    (h1 : (FiniteFloat.ofScientific false (lo + 1) (e - c + 1) == some p) = ok (lo + 1)) :
    Lynx.Conversions.candidateDigits p e c = rs_cw ok p e c := by
  unfold Lynx.Conversions.candidateDigits rs_cw
  simp only [hlo, List.filter_cons, List.filter_nil, h0, h1]
  rfl

/-- A float strictly nearer `d * 10 ^ s` than `p` keeps `d * 10 ^ s` from rounding to `p`. -/
theorem rs_no (d : Nat) (s : Int) (p q : FiniteFloat)
    (h : (q.toRat - (d : Rat) * 10 ^ s) * (q.toRat - (d : Rat) * 10 ^ s) <
      (p.toRat - (d : Rat) * 10 ^ s) * (p.toRat - (d : Rat) * 10 ^ s)) :
    (FiniteFloat.ofScientific false d s == some p) = false := by
  rw [Bool.eq_false_iff]
  intro hb
  have n := FiniteFloat.ofScientific_nearest (beq_iff_eq.mp hb)
  simp only [Bool.false_eq_true, ↓reduceIte] at n
  exact absurd (n q).1 (Rat.not_le.mpr h)

/-- Values from `2 ^ 1024 - 2 ^ 970` overflow. -/
theorem rs_big (d : Nat) (s : Int) (p : FiniteFloat)
    (h : (2 ^ 1024 - 2 ^ 970 : Rat) ≤ (d : Rat) * 10 ^ s) :
    (FiniteFloat.ofScientific false d s == some p) = false := by
  rw [Bool.eq_false_iff]
  intro hb
  exact absurd h (Rat.not_le.mpr (FiniteFloat.ofScientific_lt (beq_iff_eq.mp hb)))

/-- A value between the midpoints around the positive normal float `p` rounds to `p`. -/
theorem rs_yes (d : Nat) (s : Int) (p : FiniteFloat) (hp : p.negative = false)
    (hlo : (2 ^ 53 - 1 : Rat) * 2 ^ (-1075 : Int) < (d : Rat) * 10 ^ s)
    (h0 : 0 ≤ (d : Rat) * 10 ^ s)
    (hhi : (d : Rat) * 10 ^ s < 2 ^ 1024 - 2 ^ 970) (hmid : Mid ((d : Rat) * 10 ^ s) p) :
    (FiniteFloat.ofScientific false d s == some p) = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (FiniteFloat.ofScientific_isSome false d s hhi)
  have n := FiniteFloat.ofScientific_nearest hw
  simp only [Bool.false_eq_true, ↓reduceIte] at n
  obtain ⟨neg, mid⟩ := rt_mid _ w h0 hhi (rt_normal _ w hlo n) n
  obtain ⟨he, hf⟩ := mid_unique _ w p mid hmid
  have : w = p := by
    obtain ⟨wn, we, wf⟩ := w
    obtain ⟨pn, pe, pf⟩ := p
    simp only at neg hp he hf
    subst neg hp he hf
    rfl
  rw [hw, this]
  exact beq_self_eq_true _

/-- The positive largest finite float. -/
def rs_pmax : FiniteFloat := ⟨false, ⟨2046, by decide⟩, ⟨2 ^ 52 - 1, by decide⟩⟩

/-- The float below the largest finite one. -/
def rs_below_max : FiniteFloat := ⟨false, ⟨2046, by decide⟩, ⟨2 ^ 52 - 2, by decide⟩⟩

/-- The positive smallest normal float. -/
def rs_pmin : FiniteFloat := ⟨false, ⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- The largest subnormal float. -/
def rs_below_min : FiniteFloat := ⟨false, ⟨0, by decide⟩, ⟨2 ^ 52 - 1, by decide⟩⟩

/-- The float above the smallest normal one. -/
def rs_above_min : FiniteFloat := ⟨false, ⟨1, by decide⟩, ⟨1, by decide⟩⟩

theorem rs_max_1 : Lynx.Conversions.candidateDigits rs_pmax 308 1 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 1 1 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_2 : Lynx.Conversions.candidateDigits rs_pmax 308 2 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 2 17 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_3 : Lynx.Conversions.candidateDigits rs_pmax 308 3 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 3 179 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_4 : Lynx.Conversions.candidateDigits rs_pmax 308 4 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 4 1797 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_5 : Lynx.Conversions.candidateDigits rs_pmax 308 5 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 5 17976 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_6 : Lynx.Conversions.candidateDigits rs_pmax 308 6 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 6 179769 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_7 : Lynx.Conversions.candidateDigits rs_pmax 308 7 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 7 1797693 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_8 : Lynx.Conversions.candidateDigits rs_pmax 308 8 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 8 17976931 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_9 : Lynx.Conversions.candidateDigits rs_pmax 308 9 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 9 179769313 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_10 : Lynx.Conversions.candidateDigits rs_pmax 308 10 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 10 1797693134 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_11 : Lynx.Conversions.candidateDigits rs_pmax 308 11 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 11 17976931348 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_12 : Lynx.Conversions.candidateDigits rs_pmax 308 12 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 12 179769313486 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_13 : Lynx.Conversions.candidateDigits rs_pmax 308 13 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 13 1797693134862 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_14 : Lynx.Conversions.candidateDigits rs_pmax 308 14 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 14 17976931348623 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_15 : Lynx.Conversions.candidateDigits rs_pmax 308 15 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 15 179769313486231 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_max_16 : Lynx.Conversions.candidateDigits rs_pmax 308 16 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmax 308 16 1797693134862315 (by decide +kernel)
    (rs_no _ _ _ rs_below_max (by decide +kernel)) (rs_big _ _ _ (by decide +kernel))]
  decide +kernel

theorem rs_min_1 : Lynx.Conversions.candidateDigits rs_pmin (-308) 1 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 1 2 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_2 : Lynx.Conversions.candidateDigits rs_pmin (-308) 2 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 2 22 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_3 : Lynx.Conversions.candidateDigits rs_pmin (-308) 3 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 3 222 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_4 : Lynx.Conversions.candidateDigits rs_pmin (-308) 4 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 4 2225 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_5 : Lynx.Conversions.candidateDigits rs_pmin (-308) 5 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 5 22250 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_6 : Lynx.Conversions.candidateDigits rs_pmin (-308) 6 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 6 222507 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_7 : Lynx.Conversions.candidateDigits rs_pmin (-308) 7 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 7 2225073 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_8 : Lynx.Conversions.candidateDigits rs_pmin (-308) 8 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 8 22250738 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_9 : Lynx.Conversions.candidateDigits rs_pmin (-308) 9 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 9 222507385 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_10 : Lynx.Conversions.candidateDigits rs_pmin (-308) 10 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 10 2225073858 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_11 : Lynx.Conversions.candidateDigits rs_pmin (-308) 11 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 11 22250738585 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_12 : Lynx.Conversions.candidateDigits rs_pmin (-308) 12 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 12 222507385850 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_13 : Lynx.Conversions.candidateDigits rs_pmin (-308) 13 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 13 2225073858507 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_14 : Lynx.Conversions.candidateDigits rs_pmin (-308) 14 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 14 22250738585072 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_15 : Lynx.Conversions.candidateDigits rs_pmin (-308) 15 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 15 222507385850720 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_min_16 : Lynx.Conversions.candidateDigits rs_pmin (-308) 16 = none := by
  rw [rs_cw_eq (fun _ => false) rs_pmin (-308) 16 2225073858507201 (by decide +kernel)
    (rs_no _ _ _ rs_below_min (by decide +kernel)) (rs_no _ _ _ rs_above_min (by decide +kernel))]
  decide +kernel

theorem rs_max_17 :
    Lynx.Conversions.candidateDigits rs_pmax 308 17 = some (17976931348623157, 292) := by
  rw [rs_cw_eq (fun _ => true) rs_pmax 308 17 17976931348623157 (by decide +kernel)
    (rs_yes _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold Mid; decide +kernel))
    (rs_yes _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold Mid; decide +kernel))]
  decide +kernel

theorem rs_min_17 :
    Lynx.Conversions.candidateDigits rs_pmin (-308) 17 = some (22250738585072014, -324) := by
  rw [rs_cw_eq (fun _ => true) rs_pmin (-308) 17 22250738585072013 (by decide +kernel)
    (rs_yes _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold Mid; decide +kernel))
    (rs_yes _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold Mid; decide +kernel))]
  decide +kernel

theorem rs_sd (value : FiniteFloat) (e : Int) (r : Nat × Int)
    (he : Lynx.Conversions.decimalExponent value.magnitude = e)
    (h : (List.range' 1 17).findSome?
      (Lynx.Conversions.candidateDigits { value with negative := false } e) = some r) :
    Lynx.Conversions.shortestDigits value = r := by
  unfold Lynx.Conversions.shortestDigits
  simp only [he, h, Option.getD_some]

set_option maxRecDepth 10000 in
theorem rs_de_max (b : Bool) :
    Lynx.Conversions.decimalExponent
      (FiniteFloat.magnitude ⟨b, ⟨2046, by decide⟩, ⟨2 ^ 52 - 1, by decide⟩⟩) = 308 := by
  cases b <;> decide +kernel

set_option maxRecDepth 10000 in
theorem rs_de_min (b : Bool) :
    Lynx.Conversions.decimalExponent (FiniteFloat.magnitude ⟨b, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) =
      -308 := by
  cases b <;> decide +kernel

theorem rs_range : List.range' 1 17 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] :=
  rfl

theorem rs_max_find :
    (List.range' 1 17).findSome? (Lynx.Conversions.candidateDigits rs_pmax 308) =
      some (17976931348623157, 292) := by
  simp only [rs_range, List.findSome?_cons, rs_max_1, rs_max_2, rs_max_3, rs_max_4, rs_max_5,
    rs_max_6, rs_max_7, rs_max_8, rs_max_9, rs_max_10, rs_max_11, rs_max_12, rs_max_13,
    rs_max_14, rs_max_15, rs_max_16, rs_max_17]

theorem rs_min_find :
    (List.range' 1 17).findSome? (Lynx.Conversions.candidateDigits rs_pmin (-308)) =
      some (22250738585072014, -324) := by
  simp only [rs_range, List.findSome?_cons, rs_min_1, rs_min_2, rs_min_3, rs_min_4, rs_min_5,
    rs_min_6, rs_min_7, rs_min_8, rs_min_9, rs_min_10, rs_min_11, rs_min_12, rs_min_13,
    rs_min_14, rs_min_15, rs_min_16, rs_min_17]

theorem rs_sd_max (b : Bool) :
    Lynx.Conversions.shortestDigits ⟨b, ⟨2046, by decide⟩, ⟨2 ^ 52 - 1, by decide⟩⟩ =
      (17976931348623157, 292) :=
  rs_sd _ 308 _ (rs_de_max b) rs_max_find

theorem rs_sd_min (b : Bool) :
    Lynx.Conversions.shortestDigits ⟨b, ⟨1, by decide⟩, ⟨0, by decide⟩⟩ = (22250738585072014, -324) :=
  rs_sd _ (-308) _ (rs_de_min b) rs_min_find

/-- `float_to_binary(f, [:short])` of the largest finite float is `1.7976931348623157e308`. -/
theorem rt_short_max (b : Bool) :
    Lynx.Conversions.shortBytes ⟨b, ⟨2046, by decide⟩, ⟨2 ^ 52 - 1, by decide⟩⟩ =
      (if b then [45] else []) ++
        [49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52, 56, 54, 50, 51, 49, 53, 55, 101, 51, 48, 56] := by
  unfold Lynx.Conversions.shortBytes
  rw [rs_sd_max b]
  cases b <;> decide +kernel

/-- `float_to_binary(f, [:short])` of the smallest normal float is `2.2250738585072014e-308`. -/
theorem rt_short_min (b : Bool) :
    Lynx.Conversions.shortBytes ⟨b, ⟨1, by decide⟩, ⟨0, by decide⟩⟩ =
      (if b then [45] else []) ++
        [50, 46, 50, 50, 53, 48, 55, 51, 56, 53, 56, 53, 48, 55, 50, 48, 49, 52, 101, 45, 51, 48, 56] := by
  unfold Lynx.Conversions.shortBytes
  rw [rs_sd_min b]
  cases b <;> decide +kernel

end DecimalLaws
