module

public import DecimalLaws.Wellformed

@[expose] public section

/-!
`parse/1` on a text that starts with a letter of `inf` or `nan`. The first three `parse_unsign/2`
clauses lowercase the ASCII letters after the first byte with `String.downcase/2` and compare
them with `nfinity`, `nf` or `an`; a text of fewer than three bytes reaches the digit scan, which
reads no digits. This proves the `parse_infinity`, `parse_nan` and `parse_letter_error` laws.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

/-- A byte with ASCII uppercase letters lowered, as `String.downcase/2` with `:ascii` does. -/
def lowerB (b : UInt8) : UInt8 := if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b + 32 else b

/-- The list of lowered bytes `downcase_ascii/1` builds. -/
def lowL : List UInt8 → Term
  | [] => .nil
  | b :: r => .cons (.integer (lowerB b).toNat) (lowL r)

theorem matchTail_bin1 (l : List UInt8) : Term.Bitstring.matchTail (bin l) (.atom "all") 1 = true := by
  simp [bin, Term.Bitstring.matchTail, Nat.mod_one]

theorem lowerB_nat (b : UInt8) :
    (lowerB b).toNat = if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b.toNat + 32 else b.toNat := by
  unfold lowerB
  split <;> simp
  omega

theorem lowerB_toNat (b : UInt8) :
    ((lowerB b).toNat : Int) = if 65 ≤ (b.toNat : Int) ∧ (b.toNat : Int) ≤ 90 then b.toNat + 32 else b.toNat := by
  rw [lowerB_nat]
  split <;> split <;> omega

theorem downcase_ascii_code (l : List UInt8) : Elixir.String.«downcase_ascii/1» (bin l) = .ok (lowL l) := by
  induction l with
  | nil =>
    rw [Elixir.String.«downcase_ascii/1»]
    simp [matchInteger_bin_nil, matchEnd_bin_nil, lowL]
  | cons b r ih =>
    rw [Elixir.String.«downcase_ascii/1»]
    simp only [matchInteger_bin_cons, Term.Bitstring.extract_some, matchTail_bin1]
    have e := lowerB_toNat b
    by_cases h : (65 : Int) ≤ b.toNat ∧ (b.toNat : Int) ≤ 90
    · simp only [h, and_self, ↓reduceIte] at e
      simp [h, ih, lowL, e]
    · simp only [h, ↓reduceIte] at e
      by_cases h1 : (65 : Int) ≤ b.toNat
      · have h2 : ¬ (b.toNat : Int) ≤ 90 := by omega
        simp [h1, h2, ih, lowL, e]
      · simp [h1, ih, lowL, e]

theorem iodata_lowL (l : List UInt8) : iodataBytes (lowL l) = some ⟨(l.map lowerB).toArray⟩ := by
  induction l with
  | nil => simp [lowL, iodata_nil]
  | cons b r ih =>
    rw [lowL, iodata_cons_int _ (by omega) (by have := (lowerB b).toNat_lt; omega), ih]
    simp only [Option.map_some, Option.some.injEq]
    have e : UInt8.ofNat ((lowerB b).toNat : Int).toNat = lowerB b := by simp
    rw [e]
    exact mk_append [lowerB b] _

theorem downcase_bin (l : List UInt8) :
    Elixir.String.«downcase/2» (bin l) (.atom "ascii") = .ok (bin (l.map lowerB)) := by
  cases l with
  | nil => rfl
  | cons b r =>
    have h := downcase_ascii_code (b :: r)
    have i := iolist_bin _ (iodata_lowL (b :: r))
    simp only [bin] at h i ⊢
    simp only [Elixir.String.«downcase/2», h, Lynx.Except.ok_bind, i]

open Elixir.Decimal.StringLawsTest in
theorem ascii_lower_code (b : UInt8) : «ascii_lower/1» (.integer b.toNat) = .ok (.integer (lowerB b).toNat) := by
  have e := lowerB_toNat b
  rw [«ascii_lower/1»]
  by_cases h : (65 : Int) ≤ b.toNat ∧ (b.toNat : Int) ≤ 90
  · simp only [h, and_self, ↓reduceIte] at e
    simp [h, e, Erlang.erlang.«is_integer/1»]
  · simp only [h, ↓reduceIte] at e
    by_cases h1 : (65 : Int) ≤ b.toNat
    · have h2 : ¬ (b.toNat : Int) ≤ 90 := by omega
      simp [h1, h2, e, Erlang.erlang.«is_integer/1»]
    · simp [h1, e, Erlang.erlang.«is_integer/1»]

open Elixir.Decimal.StringLawsTest in
theorem prefix_code (W T : List UInt8) :
    «prefix?/2» (bin T) (bin W) = .ok (if (T.take W.length).map lowerB = W then Term.true else Term.false) := by
  induction W generalizing T with
  | nil => rw [«prefix?/2»]; simp [matchEnd_bin_nil]
  | cons w ws ih =>
    cases T with
    | nil =>
      rw [«prefix?/2»]
      simp [matchEnd_bin_cons, matchInteger_bin_nil]
    | cons b t =>
      rw [«prefix?/2»]
      simp [matchEnd_bin_cons, matchInteger_bin_cons, matchTail_bin, ascii_lower_code, ih]
      by_cases h : lowerB b = w
      · simp [h]
      · have : ¬ (((lowerB b).toNat : Int) = (w.toNat : Int)) := by
          intro e; exact h (UInt8.toNat_inj.mp (by omega))
        simp [h, this]

/-- Bytes read as a big-endian integer, as a binary pattern of whole bytes matches them. -/
def be (l : List UInt8) : Nat := l.foldl (fun v b => v * 256 + b.toNat) 0

theorem matchInteger_bin_pre (H R : List UInt8) (w : Int) (h : H.length * 8 = w) :
    Term.Bitstring.matchInteger (bin (H ++ R)) (.integer w) 1 false false = some (.integer (be H), bin R) := by
  have := Term.Bitstring.matchInteger_bytes H R (Term.Bitstring.valid_aligned _) w h
  simpa [bin, be] using this

theorem matchInteger_bin_all (l : List UInt8) (w : Int) (h : l.length * 8 = w) :
    Term.Bitstring.matchInteger (bin l) (.integer w) 1 false false = some (.integer (be l), bin []) := by
  simpa using matchInteger_bin_pre l [] w h

theorem matchInteger_bin_take (L : List UInt8) (k : Nat) (w : Int) (h : (k : Int) * 8 = w) (hk : k ≤ L.length) :
    Term.Bitstring.matchInteger (bin L) (.integer w) 1 false false =
      some (.integer (be (L.take k)), bin (L.drop k)) := by
  have := matchInteger_bin_pre (L.take k) (L.drop k) w (by simp [hk]; omega)
  rwa [List.take_append_drop] at this

theorem be_nfinity (L : List UInt8) (h : L.length = 7) :
    (be L : Int) = 31074850448176249 ↔ L = [110, 102, 105, 110, 105, 116, 121] := by
  match L, h with
  | [a1, a2, a3, a4, a5, a6, a7], _ =>
    have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt; have := a4.toNat_lt
    have := a5.toNat_lt; have := a6.toNat_lt; have := a7.toNat_lt
    simp only [be, List.foldl_cons, List.foldl_nil, List.cons.injEq, and_true]
    constructor
    · intro e
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp <;> omega
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp

theorem be_two (L : List UInt8) (h : L.length = 2) (x y : UInt8) :
    (be L : Int) = x.toNat * 256 + y.toNat ↔ L = [x, y] := by
  match L, h with
  | [a1, a2], _ =>
    have := a1.toNat_lt; have := a2.toNat_lt; have := x.toNat_lt; have := y.toNat_lt
    simp only [be, List.foldl_cons, List.foldl_nil, List.cons.injEq, and_true]
    constructor
    · intro e
      refine ⟨?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> omega
    · rintro ⟨rfl, rfl⟩
      simp

/-- The struct `parse/1` builds for a special value, in its field order. -/
abbrev spc (s : Int) (c : String) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "coef", .atom c), (.atom "exp", .integer 0),
    (.atom "sign", .integer s)]

theorem pu_inf_long (d : Dispatcher) (lim : Term) (b : UInt8) (hb : b.toNat = 105 ∨ b.toNat = 73)
    (A R : List UInt8) (hA : A.length = 7) :
    Elixir.Decimal.«parse_unsign/2» d (bin (b :: A ++ R)) lim =
      .ok (if A.map lowerB = [110, 102, 105, 110, 105, 116, 121] then .tuple #[spc 1 "inf", bin R]
        else if (A.take 2).map lowerB = [110, 102] then .tuple #[spc 1 "inf", bin (A.drop 2 ++ R)]
        else .atom "error") := by
  rw [Elixir.Decimal.«parse_unsign/2»]
  simp only [List.cons_append, matchInteger_bin_cons, Term.Bitstring.extract_some, matchBinary_bin _ 7 (by decide),
    extract_ite]
  have g : Term.isMember (.integer b.toNat) [.integer 105, .integer 73] = .atom "true" := by
    rcases hb with h | h <;> simp [Term.isMember_cons, h]
  have t7 : Int.toNat 7 = 7 := rfl
  simp only [t7, List.length_append, hA, Nat.le_add_right, ↓reduceIte, List.take_left', List.drop_left',
    matchTail_bin, g, guard_true, downcase_bin, Lynx.Except.ok_bind]
  have lL : (A.map lowerB).length = 7 := by simp [hA]
  rw [List.map_take]
  generalize A.map lowerB = L at *
  rw [matchInteger_bin_all L 56 (by simp [lL]), matchInteger_bin_take L 2 16 (by simp) (by omega)]
  simp only [Term.Bitstring.extract_some]
  by_cases h1 : L = [110, 102, 105, 110, 105, 116, 121]
  · subst h1
    simp [be, matchEnd_bin_nil]
  · have hne : (be L : Int) ≠ 31074850448176249 := fun e => h1 ((be_nfinity L lL).mp e)
    simp only [h1, ↓reduceIte]
    split
    · rename_i e; simp at e; exact absurd e hne
    by_cases h2 : L.take 2 = [110, 102]
    · rw [h2]
      simp [be, matchTail_bin, byte_size_bin]
      have e : ((A.length : Int) + R.length + 1 - 3) = ((A.length + R.length - 2 : Nat) : Int) := by omega
      have d2 : (A ++ R).drop 2 = A.drop 2 ++ R := List.drop_append_of_le_length (by omega)
      have bp := binary_part_bin (b :: (A ++ R)) 3 (A.length + R.length - 2) (by simp; omega)
      rw [e]
      exact (congrArg (fun x => x >>= _) bp).trans (by
        simp only [List.drop_succ_cons, d2, Lynx.Except.ok_bind]
        rw [List.take_of_length_le (by simp; omega)])

    · have hne2 : (be (L.take 2) : Int) ≠ 28262 := fun e =>
        h2 ((be_two (L.take 2) (by simp; omega) 110 102).mp (by simpa using e))
      simp only [h2, ↓reduceIte]
      split
      · rename_i e; simp at e; exact absurd e hne2
      rfl

theorem pu_inf_short (d : Dispatcher) (lim : Term) (b : UInt8) (hb : b.toNat = 105 ∨ b.toNat = 73)
    (A R : List UInt8) (hA : A.length = 2) (hR : R.length < 5) :
    Elixir.Decimal.«parse_unsign/2» d (bin (b :: A ++ R)) lim =
      .ok (if A.map lowerB = [110, 102] then .tuple #[spc 1 "inf", bin R] else .atom "error") := by
  rw [Elixir.Decimal.«parse_unsign/2»]
  simp only [List.cons_append, matchInteger_bin_cons, Term.Bitstring.extract_some, matchBinary_bin _ 7 (by decide),
    matchBinary_bin _ 2 (by decide), extract_ite]
  have g : Term.isMember (.integer b.toNat) [.integer 105, .integer 73] = .atom "true" := by
    rcases hb with h | h <;> simp [Term.isMember_cons, h]
  have t7 : Int.toNat 7 = 7 := rfl
  have t2 : Int.toNat 2 = 2 := rfl
  have n7 : ¬ 7 ≤ 2 + R.length := by omega
  simp only [t7, t2, List.length_append, hA, n7, ↓reduceIte, Nat.le_add_right, List.take_left', List.drop_left',
    matchTail_bin, g, guard_true, downcase_bin, Lynx.Except.ok_bind]
  rw [bin_lit, eq_bins]
  by_cases h : A.map lowerB = [110, 102] <;> simp [h]

theorem pu_nan (d : Dispatcher) (lim : Term) (b : UInt8) (hb : b.toNat = 110 ∨ b.toNat = 78)
    (A R : List UInt8) (hA : A.length = 2) :
    Elixir.Decimal.«parse_unsign/2» d (bin (b :: A ++ R)) lim =
      .ok (if A.map lowerB = [97, 110] then .tuple #[spc 1 "NaN", bin R] else .atom "error") := by
  rw [Elixir.Decimal.«parse_unsign/2»]
  simp only [List.cons_append, matchInteger_bin_cons, Term.Bitstring.extract_some, matchBinary_bin _ 7 (by decide),
    matchBinary_bin _ 2 (by decide), extract_ite]
  have g1 : Term.isMember (.integer b.toNat) [.integer 105, .integer 73] = .atom "false" := by
    rcases hb with h | h <;> simp [Term.isMember_cons, h]
  have g2 : Term.isMember (.integer b.toNat) [.integer 110, .integer 78] = .atom "true" := by
    rcases hb with h | h <;> simp [Term.isMember_cons, h]
  have t7 : Int.toNat 7 = 7 := rfl
  have t2 : Int.toNat 2 = 2 := rfl
  simp only [t7, t2, List.length_append, hA, Nat.le_add_right, ↓reduceIte, List.take_left', List.drop_left',
    matchTail_bin, g1, g2, guard_true, guard_false, downcase_bin, Lynx.Except.ok_bind, ite_self]
  rw [bin_lit, eq_bins]
  by_cases h : A.map lowerB = [97, 110] <;> simp [h]

theorem pu_short (d : Dispatcher) (lim : Term) (b : UInt8)
    (hb : b.toNat = 105 ∨ b.toNat = 73 ∨ b.toNat = 110 ∨ b.toNat = 78) (r : List UInt8) (hr : r.length < 2) :
    Elixir.Decimal.«parse_unsign/2» d (bin (b :: r)) lim = .ok (.atom "error") := by
  rw [Elixir.Decimal.«parse_unsign/2»]
  simp only [matchInteger_bin_cons, Term.Bitstring.extract_some, matchBinary_bin _ 7 (by decide),
    matchBinary_bin _ 2 (by decide), extract_ite]
  have t7 : Int.toNat 7 = 7 := rfl
  have t2 : Int.toNat 2 = 2 := rfl
  have n7 : ¬ 7 ≤ r.length := by omega
  have n2 : ¬ 2 ≤ r.length := by omega
  simp only [t7, t2, n7, n2, ↓reduceIte]
  obtain ⟨acc, hp, -⟩ := pdc_start [] (b :: r) (by simp) (by simp [isDig]; omega)
  simp only [List.nil_append] at hp
  rw [hp]
  simp only [matchInteger_bin_cons, Term.Bitstring.extract_some, Lynx.Except.ok_bind]
  split
  · rename_i e; simp at e; omega
  simp [lzc]

theorem parse_spc (d : Dispatcher) (S : List UInt8) (hS : S = [] ∨ S = [43] ∨ S = [45]) (b : UInt8)
    (r : List UInt8) (hb : (b.toNat : Int) ≠ 43 ∧ (b.toNat : Int) ≠ 45) (c : String) (R : List UInt8)
    (h : Elixir.Decimal.«parse_unsign/2» d (bin (b :: r)) limits = .ok (.tuple #[spc 1 c, bin R])) :
    Elixir.Decimal.«parse/1» d (bin (S ++ b :: r)) = .ok (.tuple #[spc (if S = [45] then -1 else 1) c, bin R]) := by
  rcases hS with rfl | rfl | rfl
  · rw [parse_plain d [] (by simp) b r hb, h]; simp
  · rw [parse_plain d [43] (by simp) b r hb, h]; simp
  · rw [parse_bin, Elixir.Decimal.«parse_with_limits/2».eq_def]
    simp [matchInteger_bin_cons, matchTail_bin, h, Term.getMapKeys]
    rfl

theorem parse_err (d : Dispatcher) (S : List UInt8) (hS : S = [] ∨ S = [43] ∨ S = [45]) (b : UInt8)
    (r : List UInt8) (hb : (b.toNat : Int) ≠ 43 ∧ (b.toNat : Int) ≠ 45)
    (h : Elixir.Decimal.«parse_unsign/2» d (bin (b :: r)) limits = .ok (.atom "error")) :
    Elixir.Decimal.«parse/1» d (bin (S ++ b :: r)) = .ok (.atom "error") := by
  rcases hS with rfl | rfl | rfl
  · rw [parse_plain d [] (by simp) b r hb, h]
  · rw [parse_plain d [43] (by simp) b r hb, h]
  · exact parse_minus_err d b r h

theorem binary_spec (t : Term) (h : Erlang.erlang.«is_binary/1» t = .ok Term.true) : ∃ T, t = bin T := by
  cases t with
  | bitstring bytes last v =>
    by_cases hl : last = 0
    · subst hl; exact ⟨_, bitstring_bin bytes v⟩
    · exfalso
      revert h
      unfold Erlang.erlang.«is_binary/1»
      split
      · rename_i e; cases e; exact absurd rfl hl
      · simp [Term.true, Term.false]
  | _ => simp [Erlang.erlang.«is_binary/1», Term.true, Term.false] at h

/-- The struct the `special/2` helper builds, in its field order. -/
abbrev spcL (s : Int) (c : String) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "exp", .integer 0), (.atom "sign", .integer s),
    (.atom "coef", .atom c)]

open Elixir.Decimal.StringLawsTest in
theorem special_code (S : List UInt8) (hS : S = [] ∨ S = [43] ∨ S = [45]) (c : String) :
    «special/2» (bin S) (.atom c) = .ok (spcL (if S = [45] then -1 else 1) c) := by
  rcases hS with rfl | rfl | rfl <;> simp [«special/2», bin_lit, eq_bins, Term.true, Term.false]

open Elixir.Decimal.StringLawsTest in
theorem drop_code (T : List UInt8) (k : Nat) (hk : k ≤ T.length) :
    «drop/2» (bin T) (.integer k) = .ok (bin (T.drop k)) := by
  have e : ((T.length : Int) - k) = ((T.length - k : Nat) : Int) := by omega
  simp only [«drop/2», byte_size_bin, Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», e]
  rw [binary_part_bin T k (T.length - k) (by omega), List.take_of_length_le (by simp)]

theorem spc_eq (s : Int) (c : String) (R : List UInt8) :
    Erlang.erlang.«==/2» (.tuple #[spc s c, bin R]) (.tuple #[spcL s c, bin R]) = .ok Term.true := by
  have h : Term.compare (Term.fuel (spc s c) (spcL s c)) (spc s c) (spcL s c) = .eq := by
    apply Term.map_compare_eq_of_lookup
    intro q
    by_cases q1 : q = .atom "__struct__"
    · subst q1; simp [Term.mapLookup]
    by_cases q2 : q = .atom "exp"
    · subst q2; simp [Term.mapLookup]
    by_cases q3 : q = .atom "sign"
    · subst q3; simp [Term.mapLookup]
    by_cases q4 : q = .atom "coef"
    · subst q4; simp [Term.mapLookup]
    simp [Term.mapLookup, q1, q2, q3, q4]
  simp only [Erlang.erlang.«==/2», Term.equal_eq_decide, Term.compare_tuple, List.compareLex_cons_cons,
    List.compareLex_nil_nil, h, Term.compare_self]
  rfl

theorem lowerB_eq_i (b : UInt8) (h : lowerB b = 105) : b.toNat = 105 ∨ b.toNat = 73 := by
  have := lowerB_nat b
  rw [h] at this
  split at this <;> simp at this <;> omega

theorem parse_inf_text (d : Dispatcher) (S : List UInt8) (hS : S = [] ∨ S = [43] ∨ S = [45]) (T : List UInt8)
    (hT : (T.take 3).map lowerB = [105, 110, 102]) :
    Elixir.Decimal.«parse/1» d (bin (S ++ T)) =
      .ok (.tuple #[spc (if S = [45] then -1 else 1) "inf",
        bin (T.drop (if (T.take 8).map lowerB = [105, 110, 102, 105, 110, 105, 116, 121] then 8 else 3))]) := by
  obtain ⟨b, r, rfl⟩ : ∃ b r, T = b :: r := by
    cases T with
    | nil => simp at hT
    | cons b r => exact ⟨b, r, rfl⟩
  simp only [List.take_succ_cons, List.map_cons, List.cons.injEq] at hT
  obtain ⟨h0, h12⟩ := hT
  have hb := lowerB_eq_i b h0
  apply parse_spc d S hS b r (by omega) "inf"
  simp only [List.take_succ_cons, List.map_cons, h0, List.cons.injEq, true_and]
  by_cases hl : 7 ≤ r.length
  · have := pu_inf_long d limits b hb (r.take 7) (r.drop 7) (by simp; omega)
    rw [List.cons_append, List.take_append_drop] at this
    rw [this]
    have e2 : (List.take 2 (List.take 7 r)).map lowerB = [110, 102] := by
      rw [List.take_take]; simpa using h12
    simp only [e2, ↓reduceIte, List.map_take]
    have d2 : List.drop 2 (List.take 7 r) ++ List.drop 7 r = r.drop 2 := by
      rw [← List.drop_append_of_le_length (by simp; omega), List.take_append_drop]
    split <;> simp [d2]
  · have l2 : 2 ≤ r.length := by
      have := congrArg List.length h12
      simp at this; omega
    have := pu_inf_short d limits b hb (r.take 2) (r.drop 2) (by simp; omega) (by simp; omega)
    rw [List.cons_append, List.take_append_drop] at this
    rw [this]
    have n7 : List.take 7 (List.map lowerB r) ≠ [110, 102, 105, 110, 105, 116, 121] := by
      intro e
      have := congrArg List.length e
      simp at this; omega
    simp [h12, n7]

theorem lowerB_eq_n (b : UInt8) (h : lowerB b = 110) : b.toNat = 110 ∨ b.toNat = 78 := by
  have := lowerB_nat b
  rw [h] at this
  split at this <;> simp at this <;> omega

theorem parse_nan_text (d : Dispatcher) (S : List UInt8) (hS : S = [] ∨ S = [43] ∨ S = [45]) (T : List UInt8)
    (hT : (T.take 3).map lowerB = [110, 97, 110]) :
    Elixir.Decimal.«parse/1» d (bin (S ++ T)) =
      .ok (.tuple #[spc (if S = [45] then -1 else 1) "NaN", bin (T.drop 3)]) := by
  obtain ⟨b, r, rfl⟩ : ∃ b r, T = b :: r := by
    cases T with
    | nil => simp at hT
    | cons b r => exact ⟨b, r, rfl⟩
  simp only [List.take_succ_cons, List.map_cons, List.cons.injEq] at hT
  obtain ⟨h0, h12⟩ := hT
  have hb := lowerB_eq_n b h0
  apply parse_spc d S hS b r (by omega) "NaN"
  have l2 : 2 ≤ r.length := by
    have := congrArg List.length h12
    simp at this; omega
  have := pu_nan d limits b hb (r.take 2) (r.drop 2) (by simp; omega)
  rw [List.cons_append, List.take_append_drop] at this
  rw [this]
  simp [h12]

theorem parse_letter_text (d : Dispatcher) (S : List UInt8) (hS : S = [] ∨ S = [43] ∨ S = [45]) (b : UInt8)
    (r : List UInt8) (hb : b.toNat = 105 ∨ b.toNat = 73 ∨ b.toNat = 110 ∨ b.toNat = 78)
    (ni : ((b :: r).take 3).map lowerB ≠ [105, 110, 102]) (nn : ((b :: r).take 3).map lowerB ≠ [110, 97, 110]) :
    Elixir.Decimal.«parse/1» d (bin (S ++ b :: r)) = .ok (.atom "error") := by
  apply parse_err d S hS b r (by omega)
  by_cases hr : r.length < 2
  · exact pu_short d limits b hb r hr
  have lb := lowerB_nat b
  have l2 : 2 ≤ r.length := by omega
  have t2 : r.take 2 = (r.take 7).take 2 := by rw [List.take_take]; simp
  rcases (show (b.toNat = 105 ∨ b.toNat = 73) ∨ (b.toNat = 110 ∨ b.toNat = 78) by omega) with hi | hn
  · have e : lowerB b = 105 := UInt8.toNat_inj.mp (by rw [lb]; split <;> simp <;> omega)
    simp only [List.take_succ_cons, List.map_cons, e, ne_eq, List.cons.injEq, true_and] at ni
    by_cases hl : 7 ≤ r.length
    · have := pu_inf_long d limits b hi (r.take 7) (r.drop 7) (by simp; omega)
      rw [List.cons_append, List.take_append_drop] at this
      rw [this]
      have n1 : (r.take 7).map lowerB ≠ [110, 102, 105, 110, 105, 116, 121] := by
        intro h1; apply ni
        rw [t2, List.map_take, h1]; rfl
      rw [← t2]
      simp only [List.map_take] at n1 ni
      simp [n1, ni]
    · have := pu_inf_short d limits b hi (r.take 2) (r.drop 2) (by simp; omega) (by simp; omega)
      rw [List.cons_append, List.take_append_drop] at this
      rw [this]
      simp only [List.map_take] at ni
      simp [ni]
  · have e : lowerB b = 110 := UInt8.toNat_inj.mp (by rw [lb]; split <;> simp <;> omega)
    simp only [List.take_succ_cons, List.map_cons, e, ne_eq, List.cons.injEq, true_and] at nn
    have := pu_nan d limits b hn (r.take 2) (r.drop 2) (by simp; omega)
    rw [List.cons_append, List.take_append_drop] at this
    rw [this]
    simp only [List.map_take] at nn
    simp [nn]

open Elixir.Decimal.StringLawsTest in
theorem parse_infinity (sign text : Term)
    (requires : «parse_infinity:requires/2» sign text = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_infinity:ensures/2» Erlang.program.fun_table depth sign text = .ok Term.true := by
  simp only [«parse_infinity:requires/2», Term.true, Lynx.Except.andAlso_eq_true, Except.ok.injEq] at requires
  obtain ⟨⟨hs, hb⟩, hp⟩ := requires
  obtain ⟨S, hS, rfl⟩ := member_spec sign [[], [43], [45]] hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  obtain ⟨T, rfl⟩ := binary_spec text hb
  rw [bin_lit, prefix_code] at hp
  have hT : (T.take 3).map lowerB = [105, 110, 102] := by
    split at hp
    · assumption
    · simp [Term.false] at hp
  refine ⟨0, fun depth _ => ?_⟩
  have hl : 3 ≤ T.length := by
    have := congrArg List.length hT; simp at this; omega
  simp only [Lynx.apply_eq, «parse_infinity:ensures/2», binarySegment_bin, append_bin, Except.bind,
    Lynx.Except.ok_bind, special_code S hS, bin_lit, prefix_code, List.length_cons, List.length_nil]
  rw [parse_inf_text _ S hS T hT]
  simp only [Lynx.Except.ok_bind]
  by_cases c8 : (T.take 8).map lowerB = [105, 110, 102, 105, 110, 105, 116, 121]
  · have l8 : 8 ≤ T.length := by
      have := congrArg List.length c8; simp at this; omega
    have d8 : Elixir.Decimal.StringLawsTest.«drop/2» (bin T) (.integer 8) = .ok (bin (T.drop 8)) := drop_code T 8 l8
    simp only [List.map_take] at c8
    simp [c8, Term.isMember_cons, Term.true, d8, spc_eq]
  · have d3 : Elixir.Decimal.StringLawsTest.«drop/2» (bin T) (.integer 3) = .ok (bin (T.drop 3)) := drop_code T 3 hl
    simp only [List.map_take] at c8
    simp [c8, Term.isMember_cons, Term.false, d3, spc_eq]

open Elixir.Decimal.StringLawsTest in
theorem parse_nan (sign text : Term)
    (requires : «parse_nan:requires/2» sign text = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_nan:ensures/2» Erlang.program.fun_table depth sign text = .ok Term.true := by
  simp only [«parse_nan:requires/2», Term.true, Lynx.Except.andAlso_eq_true, Except.ok.injEq] at requires
  obtain ⟨⟨hs, hb⟩, hp⟩ := requires
  obtain ⟨S, hS, rfl⟩ := member_spec sign [[], [43], [45]] hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  obtain ⟨T, rfl⟩ := binary_spec text hb
  rw [bin_lit, prefix_code] at hp
  have hT : (T.take 3).map lowerB = [110, 97, 110] := by
    split at hp
    · assumption
    · simp [Term.false] at hp
  have hl : 3 ≤ T.length := by
    have := congrArg List.length hT; simp at this; omega
  have d3 : «drop/2» (bin T) (.integer 3) = .ok (bin (T.drop 3)) := drop_code T 3 hl
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «parse_nan:ensures/2», binarySegment_bin, append_bin, Except.bind,
    Lynx.Except.ok_bind, parse_nan_text _ S hS T hT, special_code S hS, d3, spc_eq]

theorem not_prefix {c : Prop} [Decidable c]
    (h : (do let x ← Except.ok (if c then Term.true else Term.false); Erlang.erlang.«not/1» x :
      Except Exception Term) = .ok (.atom "true")) : ¬ c := by
  by_cases hc : c <;> simp [hc, Erlang.erlang.«not/1», Term.true, Term.false] at h ⊢

open Elixir.Decimal.StringLawsTest in
theorem letter_spec (T : List UInt8) (h : «starts_with_letter?/1» (bin T) = .ok (.atom "true")) :
    ∃ b r, T = b :: r ∧ (b.toNat = 105 ∨ b.toNat = 73 ∨ b.toNat = 110 ∨ b.toNat = 78) := by
  cases T with
  | nil => rw [«starts_with_letter?/1»] at h; simp [matchInteger_bin_nil] at h
  | cons b r =>
    rw [«starts_with_letter?/1»] at h
    simp [matchInteger_bin_cons, matchTail_bin, Term.isMember_cons] at h
    exact ⟨b, r, rfl, by omega⟩

open Elixir.Decimal.StringLawsTest in
theorem parse_letter_error (sign text : Term)
    (requires : «parse_letter_error:requires/2» sign text = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_letter_error:ensures/2» Erlang.program.fun_table depth sign text = .ok Term.true := by
  simp only [«parse_letter_error:requires/2», Term.true, Lynx.Except.andAlso_eq_true, Except.ok.injEq] at requires
  obtain ⟨⟨⟨⟨hs, ht⟩, hl⟩, hi⟩, hn⟩ := requires
  obtain ⟨S, hS, rfl⟩ := member_spec sign [[], [43], [45]] hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  obtain ⟨T, rfl⟩ := binary_spec text ht
  obtain ⟨b, r, rfl, hb⟩ := letter_spec T hl
  rw [bin_lit, prefix_code] at hi hn
  have ni := not_prefix hi
  have nn := not_prefix hn
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «parse_letter_error:ensures/2», binarySegment_bin, append_bin, Except.bind,
    Lynx.Except.ok_bind, parse_letter_text _ S hS b r hb ni nn]
  exact Erlang.erlang.«==/2_self» _

end DecimalLaws
