module

public import DecimalLaws.Parse
public import Elixir.Decimal.StringLawsTest
public import Elixir.DecimalLaws
public import Erlang.program

@[expose] public section

/-!
`parse/1` reads back each form `to_string/1` writes for a finite decimal within the default
parse limits, which proves the `parse_to_string` law.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem parse_bin (d : Dispatcher) (l : List UInt8) :
    Elixir.Decimal.«parse/1» d (bin l) = Elixir.Decimal.«parse_with_limits/2» d (bin l) limits := rfl

theorem parse_signed (d : Dispatcher) (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (b : UInt8)
    (r : List UInt8) (hb : isDig b)
    (hT : Elixir.Decimal.«parse_unsign/2» d (bin (b :: r)) limits = .ok (.tuple #[dec 1 c e, bin []])) :
    Elixir.Decimal.«parse/1» d (bin (sgnB s ++ b :: r)) = .ok (.tuple #[dec s c e, bin []]) := by
  simp only [isDig] at hb
  have n : ∀ k : Int, (k = 43 ∨ k = 45) → ((b.toNat : Int) = k) = False := by
    intro k hk; simp; omega
  rcases hs with rfl | rfl
  · simp only [sgnB, show ¬ ((1 : Int) = -1) by decide, ↓reduceIte, List.nil_append]
    rw [parse_bin, Elixir.Decimal.«parse_with_limits/2».eq_def]
    simp only [matchInteger_bin_cons, Term.Bitstring.extract_some]
    split
    · rename_i h; simp at h; omega
    split
    · rename_i h; simp at h; omega
    exact hT
  · simp only [sgnB, ↓reduceIte, List.singleton_append]
    rw [parse_bin, Elixir.Decimal.«parse_with_limits/2».eq_def]
    simp [matchInteger_bin_cons, matchTail_bin, hT, dec, Term.getMapKeys]
    rfl

theorem lzc_replicate (k : Nat) (l : List UInt8) : lzc (List.replicate k 48 ++ l) = k + lzc l := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, lzc, ih]; omega

theorem val_replicate (k : Nat) (l : List UInt8) : val (List.replicate k 48 ++ l) = val l := by
  rw [val_append, val_zeros (List.replicate k 48) (by have := lzc_replicate k []; simpa [lzc] using this)]
  simp

theorem dg_head (c : Nat) : ∃ b r, dg c = b :: r ∧ isDig b := by
  have ne := dg_ne_nil c
  obtain ⟨b, r, h⟩ : ∃ b r, dg c = b :: r := by
    cases h : dg c with
    | nil => exact absurd h ne
    | cons b r => exact ⟨b, r, rfl⟩
  exact ⟨b, r, h, dg_digits c b (by simp [h])⟩

theorem parse_nbody (d : Dispatcher) (c : Nat) (e : Int) (hc : c < 10 ^ 34) (he : -6144 ≤ e ∧ e ≤ 0) :
    Elixir.Decimal.«parse_unsign/2» d (bin (nbody c e)) limits = .ok (.tuple #[dec 1 c e, bin []]) := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  have dd := dg_digits c
  have vd := val_dg c
  have lzd := lzc_le (dg c)
  by_cases e0 : e = 0
  · subst e0
    have := parse_unsign_code d (dg c) [] [] false 0 (dg_ne_nil c) dd (by simp) (by simp) (by simp; omega)
      (by simp) (by simpa using parse_exp_none 0 (by omega)) c (by simpa using vd.symm)
    simpa [nbody] using this
  by_cases zs : (dg c).length ≤ e.natAbs
  · have hb : nbody c e = [48] ++ (if true then 46 :: (List.replicate (e.natAbs - (dg c).length) 48 ++ dg c) else [])
        ++ [] := by
      simp [nbody, e0, zs]
    have z1 : [48] ++ (List.replicate (e.natAbs - (dg c).length) 48 ++ dg c) =
        List.replicate (e.natAbs - (dg c).length + 1) 48 ++ dg c := by
      simp [List.replicate_succ]
    have hl := lzc_replicate (e.natAbs - (dg c).length + 1) (dg c)
    have hv := val_replicate (e.natAbs - (dg c).length + 1) (dg c)
    rw [← z1] at hl hv
    have := parse_unsign_code d [48] (List.replicate (e.natAbs - (dg c).length) 48 ++ dg c) [] true e (by simp)
      (by simp [isDig]) (by
        intro b hb
        rcases List.mem_append.mp hb with h | h
        · rw [List.eq_of_mem_replicate h]; simp [isDig]
        · exact dd b h)
      (by simp) (by rw [hl]; simp; omega) (by simp)
      (by have := parse_exp_none (List.replicate (e.natAbs - (dg c).length) 48 ++ dg c).length (by simp; omega)
          rw [this]; congr; simp; omega)
      c (by rw [hv, vd])
    rw [hb]; exact this
  · obtain ⟨m, hm⟩ : ∃ m, m = (dg c).length - e.natAbs := ⟨_, rfl⟩
    have hb : nbody c e = (dg c).take m ++ (if true then 46 :: (dg c).drop m else []) ++ [] := by
      simp [nbody, e0, zs, hm]
    have tl : (dg c).take m ++ (dg c).drop m = dg c := List.take_append_drop _ _
    have dl : ((dg c).drop m).length = e.natAbs := by rw [List.length_drop]; omega
    have := parse_unsign_code d ((dg c).take m) ((dg c).drop m) [] true e
      (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
      (fun b hb => dd b (List.mem_of_mem_take hb)) (fun b hb => dd b (List.mem_of_mem_drop hb))
      (by simp) (by rw [tl]; omega) (by simp)
      (by
        have := parse_exp_none ((dg c).drop m).length (by rw [dl]; omega)
        have x : -(((dg c).drop m).length : Int) = e := by rw [dl]; omega
        rw [this, x])
      c (by rw [tl, vd])
    rw [hb]; exact this

theorem parse_body (d : Dispatcher) (c : Nat) (e : Int) (hc : c < 10 ^ 34) (he : -6144 ≤ e ∧ e ≤ 6144) :
    Elixir.Decimal.«parse_unsign/2» d (bin (body c e)) limits = .ok (.tuple #[dec 1 c e, bin []]) := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  have dd := dg_digits c
  have vd := val_dg c
  have lzd := lzc_le (dg c)
  by_cases nr : e = 0 ∨ (e < 0 ∧ -6 ≤ e + (dg c).length - 1)
  · rw [body_near c e nr]
    exact parse_nbody d c e hc (by omega)
  have e0 : ¬ e = 0 := fun h => nr (Or.inl h)
  have near : ¬ (e < 0 ∧ -6 ≤ e + (dg c).length - 1) := fun h => nr (Or.inr h)
  have adjb : -6177 ≤ e + (dg c).length - 1 ∧ e + (dg c).length - 1 ≤ 6177 := by omega
  have exl : (dg (e + (dg c).length - 1).natAbs).length ≤ 4 :=
    dg_len_le _ 4 (by decide) (by omega)
  have tail : [69] ++ (if 0 ≤ e then [43] else []) ++ itb (e + (dg c).length - 1) =
      69 :: (if decide (e < 0) then 45 else 43) :: dg (e + (dg c).length - 1).natAbs := by
    by_cases ng : e < 0
    · have : e + (dg c).length - 1 < 0 := by omega
      simp [ng, itb, this]
    · have : ¬ e + (dg c).length - 1 < 0 := by omega
      have pe : 0 ≤ e := by omega
      simp [ng, itb, this, pe]
  have hx : ∀ fs : Nat, fs = (dg c).length - 1 →
      Elixir.Decimal.«parse_exp/3» (bin (69 :: (if decide (e < 0) then 45 else 43) ::
        dg (e + (dg c).length - 1).natAbs)) (.integer fs) (.integer 6144) =
        .ok (.tuple #[.atom "ok", .integer e, bin []]) := by
    intro fs hfs
    have v := val_dg (e + (dg c).length - 1).natAbs
    have := parse_exp_some (decide (e < 0)) (dg (e + (dg c).length - 1).natAbs) fs (by omega) (dg_ne_nil _)
      (dg_digits _) exl (by by_cases ng : e < 0 <;> simp [ng, v] <;> omega)
    rw [this]
    congr 4
    by_cases ng : e < 0 <;> simp [ng, v] <;> omega
  by_cases one : 1 < (dg c).length
  · have hb : body c e = (dg c).take 1 ++ (if true then 46 :: (dg c).drop 1 else []) ++
        (69 :: (if decide (e < 0) then 45 else 43) :: dg (e + (dg c).length - 1).natAbs) := by
      rw [← tail]; simp [body, e0, near, one]
    have tl : (dg c).take 1 ++ (dg c).drop 1 = dg c := List.take_append_drop _ _
    have := parse_unsign_code d ((dg c).take 1) ((dg c).drop 1) _ true e
      (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
      (fun b hb => dd b (List.mem_of_mem_take hb)) (fun b hb => dd b (List.mem_of_mem_drop hb))
      (by simp) (by rw [tl]; omega) (Or.inr ⟨_, rfl⟩)
      (hx _ (by rw [List.length_drop])) c (by rw [tl, vd])
    rw [hb]; exact this
  · have hb : body c e = dg c ++ (if false then 46 :: [] else []) ++
        (69 :: (if decide (e < 0) then 45 else 43) :: dg (e + (dg c).length - 1).natAbs) := by
      rw [← tail]; simp [body, e0, near, one]
    have := parse_unsign_code d (dg c) [] _ false e (dg_ne_nil c) dd (by simp) (by simp)
      (by simp; omega) (Or.inr ⟨_, rfl⟩) (hx _ (by simp; omega)) c (by simpa using vd.symm)
    rw [hb]; exact this

theorem nbody_cons (c : Nat) (e : Int) : ∃ b r, nbody c e = b :: r ∧ isDig b := by
  obtain ⟨b, r, hds, hb⟩ := dg_head c
  have L1 := dg_len_pos c
  by_cases e0 : e = 0
  · exact ⟨b, r, by simp [nbody, e0, hds], hb⟩
  by_cases zs : (dg c).length ≤ e.natAbs
  · exact ⟨48, 46 :: (List.replicate (e.natAbs - (dg c).length) 48 ++ dg c), by simp [nbody, e0, zs],
      by simp [isDig]⟩
  · obtain ⟨k, hk⟩ : ∃ k, (dg c).length - e.natAbs = k + 1 := ⟨(dg c).length - e.natAbs - 1, by omega⟩
    refine ⟨b, (r.take k) ++ 46 :: (dg c).drop (k + 1), ?_, hb⟩
    simp only [nbody, e0, zs, hk, ↓reduceIte]
    rw [hds]; simp

theorem body_cons (c : Nat) (e : Int) : ∃ b r, body c e = b :: r ∧ isDig b := by
  obtain ⟨b, r, hds, hb⟩ := dg_head c
  have L1 := dg_len_pos c
  by_cases nr : e = 0 ∨ (e < 0 ∧ -6 ≤ e + (dg c).length - 1)
  · rw [body_near c e nr]; exact nbody_cons c e
  have e0 : ¬ e = 0 := fun h => nr (Or.inl h)
  have near : ¬ (e < 0 ∧ -6 ≤ e + (dg c).length - 1) := fun h => nr (Or.inr h)
  by_cases one : 1 < (dg c).length
  · refine ⟨b, 46 :: (dg c).drop 1 ++ [69] ++ (if 0 ≤ e then [43] else []) ++ itb (e + (dg c).length - 1),
      ?_, hb⟩
    simp only [body, e0, near, one, ↓reduceIte]
    rw [hds]; simp
  · refine ⟨b, r ++ [69] ++ (if 0 ≤ e then [43] else []) ++ itb (e + (dg c).length - 1), ?_, hb⟩
    simp only [body, e0, near, one, ↓reduceIte]
    rw [hds]; simp

open Elixir.Decimal.StringLawsTest Elixir.DecimalLaws in
theorem req_facts (x : Term) (h : «parse_to_string:requires/1» x = .ok Term.true) :
    ∃ (s : Int) (c : Nat) (e : Int), x = .tuple #[.integer s, .integer c, .integer e] ∧ (s = 1 ∨ s = -1) ∧
      c < 10 ^ 34 ∧ -6144 ≤ e ∧ e ≤ 6144 := by
  simp only [«parse_to_string:requires/1», Term.«true», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨hf, h2⟩, h3⟩ := h
  rw [«finite?/1».eq_def] at hf
  split at hf
  · rename_i s c e
    simp only [Lynx.Except.andAlso_eq_true] at hf
    obtain ⟨⟨⟨hs, hci⟩, hc0⟩, hei⟩ := hf
    cases c <;> simp at hci
    cases e <;> simp at hei
    rename_i c e
    simp at hs hc0
    simp [Erlang.erlang.«element/2», Erlang.erlang.«abs/1»] at h2 h3
    have hs' : s = .integer 1 ∨ s = .integer (-1) := by
      by_cases h : s = .integer 1
      · exact Or.inl h
      · exact Or.inr (hs h)
    have tc : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg hc0
    rcases hs' with rfl | rfl
    · exact ⟨1, c.toNat, e, by rw [tc], by simp, by omega, by omega, by omega⟩
    · exact ⟨-1, c.toNat, e, by rw [tc], by simp, by omega, by omega, by omega⟩
  · simp at hf

open Elixir.Decimal.StringLawsTest Elixir.DecimalLaws in
theorem parse_to_string (x : Term) (requires : «parse_to_string:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_to_string:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  obtain ⟨s, c, e, rfl, hs, hc, he⟩ := req_facts x requires
  refine ⟨0, fun depth _ => ?_⟩
  have dm : «decimal/1» (.tuple #[.integer s, .integer c, .integer e]) = .ok (dec s c e) := rfl
  obtain ⟨b, r, hbr, hb⟩ := body_cons c e
  have hp := parse_body (Dispatcher.ofTable Erlang.program.fun_table depth) c e hc he
  rw [hbr] at hp
  simp only [Lynx.apply_eq, «parse_to_string:ensures/1», dm, Lynx.Except.ok_bind, to_string_code s hs c e hc he,
    hbr, parse_signed _ s hs c e b r hb hp]
  exact Erlang.erlang.«==/2_self» _

end DecimalLaws
