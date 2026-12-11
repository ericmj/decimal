module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Common
public import DecimalLaws.FloatBase

@[expose] public section

open Lynx
open Lynx.Term (FiniteFloat)
open Lynx.Conversions

namespace DecimalLaws

def rx_bin (l : List UInt8) : Term := .bitstring ⟨l.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

theorem rx_byte (b : UInt8) (bs : List UInt8) :
    Term.Bitstring.matchInteger (rx_bin (b :: bs)) (.integer 8) 1 false false =
      some (.integer b.toNat, rx_bin bs) :=
  Term.Bitstring.matchInteger_byte b bs _

theorem rx_byte_nil : Term.Bitstring.matchInteger (rx_bin []) (.integer 8) 1 false false = none :=
  Term.Bitstring.matchInteger_byte_nil

theorem rx_two (a b : UInt8) (r : List UInt8) :
    Term.Bitstring.matchInteger (rx_bin (a :: b :: r)) (.integer 16) 1 false false =
      some (.integer (a.toNat * 256 + b.toNat), rx_bin r) := by
  have := Term.Bitstring.matchInteger_bytes [a, b] r (Term.Bitstring.valid_aligned _) 16 (by simp)
  simpa [rx_bin] using this

theorem rx_two_one (a : UInt8) :
    Term.Bitstring.matchInteger (rx_bin [a]) (.integer 16) 1 false false = none := by
  have : (Term.Bitstring.toBits ⟨[a].toArray⟩ 0).length = 8 := by
    rw [Term.Bitstring.toBits_length_aligned]; rfl
  simp [rx_bin, Term.Bitstring.matchInteger, this]

theorem rx_tail (l : List UInt8) : Term.Bitstring.matchTail (rx_bin l) (.atom "all") 8 = true := by
  have h : Term.Bitstring.bitSize ⟨l.toArray⟩ 0 % 8 = 0 := by
    unfold Term.Bitstring.bitSize; split <;> simp
  simp [rx_bin, Term.Bitstring.matchTail, h]

theorem rx_end_nil : Term.Bitstring.matchEnd (rx_bin []) = true := rfl

theorem rx_toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction i, r using ByteArray.toList.loop.induct bs with
  | case1 i r h ih =>
    rw [ByteArray.toList.loop, ite_eq_left h, ih]
    have hi : i < bs.data.size := h
    have hd : i < bs.data.toList.length := by rw [Array.length_toList]; exact hi
    rw [List.drop_eq_getElem_cons hd]
    simp [ByteArray.get!, getElem!_pos bs.data i hi]
  | case2 i r h =>
    rw [ByteArray.toList.loop, ite_eq_right h]
    have : bs.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le this, List.append_nil]

theorem rx_toList (l : List UInt8) : (ByteArray.mk l.toArray).toList = l := by
  rw [ByteArray.toList, rx_toList_loop]; simp

theorem rx_bti (l : List UInt8) (e : Int) (h : integerText l = some e) :
    Erlang.erlang.«binary_to_integer/1» (rx_bin l) = .ok (.integer e) := by
  simp [rx_bin, Erlang.erlang.«binary_to_integer/1», rx_toList, h]

theorem rx_update (c e : Int) :
    Erlang.maps.«update/3» (.atom "sign") (.integer (-1)) (dec 1 c e) = .ok (dec (-1) c e) := by
  simp [Erlang.maps.«update/3», Term.mapPut, Term.equalExact_eq_decide, Term.compareExact_atoms]


def rx_step (v : Nat) (b : UInt8) : Nat := v * 10 + (b.toNat - 48)

theorem rx_int_part (w rest : List UInt8) (hw : ∀ d ∈ w, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (c : Nat) :
    Elixir.Decimal.«shortest_integer_part/2» (rx_bin (w ++ 46 :: rest)) (.integer c) =
      Elixir.Decimal.«shortest_fraction/3» (rx_bin rest) (.integer (w.foldl rx_step c : Nat)) (.integer 0) := by
  induction w generalizing c with
  | nil =>
    rw [Elixir.Decimal.«shortest_integer_part/2».eq_def]
    simp only [List.nil_append, rx_byte, Term.Bitstring.extract_some, rx_tail]
    rfl
  | cons d w ih =>
    rw [Elixir.Decimal.«shortest_integer_part/2».eq_def]
    simp only [List.cons_append, rx_byte, Term.Bitstring.extract_some, rx_tail]
    have hd := hw d (by simp)
    split
    · rename_i h; simp at h; omega
    · rw [mul_int, Lynx.Except.ok_bind, add_int, Lynx.Except.ok_bind, sub_int, Lynx.Except.ok_bind]
      have e : (c : Int) * 10 + d.toNat - 48 = ((rx_step c d : Nat) : Int) := by simp [rx_step]; omega
      rw [e, ih (fun x m => hw x (by simp [m]))]
      rfl


theorem rx_frac_pos (fr ex : List UInt8) (hf : ∀ d ∈ fr, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (e : Int)
    (hex : (ex = [] ∧ e = 0) ∨ ∃ t, ex = 101 :: t ∧ integerText t = some e) (c n : Nat) (n0 : n ≠ 0) :
    Elixir.Decimal.«shortest_fraction/3» (rx_bin (fr ++ ex)) (.integer c) (.integer n) =
      .ok (dec 1 (fr.foldl rx_step c : Nat) (e - (n + fr.length : Nat))) := by
  induction fr generalizing c n with
  | nil =>
    rw [Elixir.Decimal.«shortest_fraction/3».eq_def]
    rcases hex with ⟨rfl, rfl⟩ | ⟨t, rfl, ht⟩
    · simp only [List.nil_append, rx_byte_nil, Term.Bitstring.extract_none, rx_end_nil]
      split
      · rename_i h; simp at h; omega
      · rw [neg_int, Lynx.Except.ok_bind]
        have : (0 : Int) - ((n + ([] : List UInt8).length : Nat) : Int) = -(n : Int) := by simp
        rw [this]
        rfl
    · simp only [List.nil_append, rx_byte, Term.Bitstring.extract_some, rx_tail, rx_bti t e ht]
      split
      · rename_i h; simp at h; omega
      · split
        · rw [Lynx.Except.ok_bind, sub_int, Lynx.Except.ok_bind]
          have : e - ((n + ([] : List UInt8).length : Nat) : Int) = e - (n : Int) := by simp
          rw [this]
          rfl
        · rename_i h; exact absurd rfl h
  | cons d fr ih =>
    rw [Elixir.Decimal.«shortest_fraction/3».eq_def]
    have hd := hf d (by simp)
    simp only [List.cons_append, rx_byte, Term.Bitstring.extract_some, rx_tail]
    split
    · rename_i h; simp at h; omega
    · split
      · rename_i h; simp at h; omega
      · rw [mul_int, Lynx.Except.ok_bind, add_int, Lynx.Except.ok_bind, sub_int, Lynx.Except.ok_bind,
          add_int, Lynx.Except.ok_bind]
        have e1 : (c : Int) * 10 + d.toNat - 48 = ((rx_step c d : Nat) : Int) := by simp [rx_step]; omega
        have e2 : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by simp
        rw [e1, e2, ih (fun x m => hf x (by simp [m])) _ _ (by omega)]
        simp only [List.foldl_cons, List.length_cons]
        congr 3
        omega


theorem rx_frac_0e (t : List UInt8) (e : Int) (ht : integerText t = some e) (c : Nat) :
    Elixir.Decimal.«shortest_fraction/3» (rx_bin (48 :: 101 :: t)) (.integer c) (.integer 0) =
      .ok (dec 1 c e) := by
  rw [Elixir.Decimal.«shortest_fraction/3».eq_def]
  simp only [rx_two, Term.Bitstring.extract_some, rx_tail, rx_bti t e ht]
  split
  · rw [Lynx.Except.ok_bind]; rfl
  · rename_i h; exact absurd rfl h

theorem rx_frac_zero (d : UInt8) (fr ex : List UInt8) (hf : ∀ x ∈ d :: fr, 48 ≤ x.toNat ∧ x.toNat ≤ 57)
    (e : Int) (hex : (ex = [] ∧ e = 0) ∨ ∃ t, ex = 101 :: t ∧ integerText t = some e) (c : Nat)
    (not0e : ¬ (d = 48 ∧ fr = [] ∧ ex ≠ [])) :
    Elixir.Decimal.«shortest_fraction/3» (rx_bin (d :: fr ++ ex)) (.integer c) (.integer 0) =
      .ok (dec 1 ((d :: fr).foldl rx_step c : Nat) (e - (d :: fr).length)) := by
  have hd := hf d (by simp)
  have rest := rx_frac_pos fr ex (fun x m => hf x (by simp [m])) e hex (rx_step c d) 1 (by omega)
  rw [Elixir.Decimal.«shortest_fraction/3».eq_def]
  simp only [List.cons_append]
  generalize hl : fr ++ ex = l at rest
  simp only [rx_byte, Term.Bitstring.extract_some, rx_tail]
  split
  · rename_i h; simp at h; omega
  · rcases l with _ | ⟨b, r⟩ <;>
      simp only [rx_two_one, rx_two, Term.Bitstring.extract_none, Term.Bitstring.extract_some]
    rotate_left
    split
    · exfalso
      rename_i h
      simp only [Term.integer.injEq] at h
      have hb := b.toNat_lt
      have d48 : d.toNat = 48 := by omega
      have b101 : b.toNat = 101 := by omega
      cases fr with
      | nil =>
        simp only [List.nil_append] at hl
        exact not0e ⟨UInt8.toNat_inj.mp (by simp [d48]), rfl, by simp [hl]⟩
      | cons f fr =>
        simp only [List.cons_append, List.cons.injEq] at hl
        have := hf f (by simp)
        rw [hl.1] at this
        omega
    all_goals
      rw [mul_int, Lynx.Except.ok_bind, add_int, Lynx.Except.ok_bind, sub_int, Lynx.Except.ok_bind,
        add_int, Lynx.Except.ok_bind]
      have e1 : (c : Int) * 10 + d.toNat - 48 = ((rx_step c d : Nat) : Int) := by simp [rx_step]; omega
      rw [e1, show (0 : Int) + 1 = ((1 : Nat) : Int) from rfl, rest]
      simp only [List.foldl_cons, List.length_cons]
      congr 3
      omega


theorem rx_to_dec_pos (w rest : List UInt8) (hw : ∀ d ∈ w, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (wne : w ≠ [])
    (c e : Int)
    (hfrac : Elixir.Decimal.«shortest_fraction/3» (rx_bin rest) (.integer (w.foldl rx_step 0 : Nat))
      (.integer 0) = .ok (dec 1 c e)) :
    Elixir.Decimal.«shortest_to_decimal/1» (rx_bin (w ++ 46 :: rest)) = .ok (dec 1 c e) := by
  obtain ⟨d, w', rfl⟩ := List.exists_cons_of_ne_nil wne
  have hd := hw d (by simp)
  rw [Elixir.Decimal.«shortest_to_decimal/1».eq_def]
  simp only [List.cons_append, rx_byte, Term.Bitstring.extract_some, rx_tail]
  split
  · rename_i h; simp at h; omega
  · rw [← List.cons_append, show (0 : Int) = ((0 : Nat) : Int) from rfl, rx_int_part _ _ hw, hfrac]

theorem rx_to_dec (neg : Bool) (w rest : List UInt8) (hw : ∀ d ∈ w, 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (wne : w ≠ []) (c e : Int)
    (hfrac : Elixir.Decimal.«shortest_fraction/3» (rx_bin rest) (.integer (w.foldl rx_step 0 : Nat))
      (.integer 0) = .ok (dec 1 c e)) :
    Elixir.Decimal.«shortest_to_decimal/1» (rx_bin ((if neg then [45] else []) ++ (w ++ 46 :: rest))) =
      .ok (dec (if neg then -1 else 1) c e) := by
  have pos := rx_to_dec_pos w rest hw wne c e hfrac
  cases neg
  · simpa using pos
  · simp only [ite_true, List.singleton_append]
    rw [Elixir.Decimal.«shortest_to_decimal/1».eq_def]
    simp only [rx_byte, Term.Bitstring.extract_some, rx_tail]
    split
    · rw [pos, Lynx.Except.ok_bind, show Erlang.erlang.«is_map/1» (dec 1 c e) = .ok (.atom "true") from rfl,
        guard_true, rx_update]
    · rename_i h; exact absurd rfl h


theorem rx_isDigit {b : UInt8} (h : 48 ≤ b.toNat ∧ b.toNat ≤ 57) : isDigit b = true := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  simpa using h

theorem rx_digitsValue {l : List UInt8} (ne : l ≠ []) (digits : ∀ b ∈ l, isDigit b = true) :
    digitsValue l = some (l.foldl rx_step 0) := by
  have empty : l.isEmpty = false := by cases l <;> simp_all
  simp [digitsValue, empty, List.all_eq_true.mpr digits]
  rfl

theorem rx_span {l : List UInt8} (digits : ∀ b ∈ l, isDigit b = true) (rest : List UInt8)
    (stop : ∀ b r, rest = b :: r → isDigit b = false) :
    (l ++ rest).span isDigit = (l, rest) := by
  suffices loop : ∀ acc, List.span.loop isDigit (l ++ rest) acc = (acc.reverse ++ l, rest) by
    unfold List.span
    simpa using loop []
  induction l with
  | nil =>
    intro acc
    cases rest with
    | nil => simp [List.span.loop]
    | cons b r => simp [List.span.loop, stop b r rfl]
  | cons b l ih =>
    intro acc
    have hb := digits b (by simp)
    simp only [List.cons_append, List.span.loop, hb]
    rw [ih (fun x mem => digits x (by simp [mem]))]
    simp

theorem rx_splitSign_digit {d : UInt8} (r : List UInt8) (hd : isDigit d = true) :
    splitSign (d :: r) = (false, d :: r) := by
  unfold splitSign
  split
  · rename_i r' eq; cases eq; simp [isDigit] at hd
  · rename_i r' eq; cases eq; simp [isDigit] at hd
  · rfl

theorem rx_parse (neg : Bool) {w fr ex : List UInt8} {e : Int}
    (wne : w ≠ []) (wd : ∀ b ∈ w, isDigit b = true) (fne : fr ≠ []) (fd : ∀ b ∈ fr, isDigit b = true)
    (hex : (ex = [] ∧ e = 0) ∨ ∃ t, ex = 101 :: t ∧ integerText t = some e) :
    parseFloat ((if neg then [45] else []) ++ (w ++ 46 :: (fr ++ ex))) =
      some (neg, (w ++ fr).foldl rx_step 0, e - fr.length) := by
  have sign : splitSign ((if neg then [45] else []) ++ (w ++ 46 :: (fr ++ ex))) =
      (neg, w ++ 46 :: (fr ++ ex)) := by
    cases neg
    · obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil wne
      simpa using rx_splitSign_digit (w' ++ 46 :: (fr ++ ex)) (wd b (by simp))
    · rfl
  have wholeSpan := rx_span wd (46 :: (fr ++ ex)) (by intro b r h; cases h; rfl)
  have fractionSpan := rx_span fd ex (by
    intro b r h
    rcases hex with ⟨rfl, -⟩ | ⟨k, rfl, -⟩
    · cases h
    · cases h; rfl)
  have value := rx_digitsValue (l := w ++ fr) (by simp [wne])
    (by intro b mem; simp only [List.mem_append] at mem; rcases mem with m | m
        · exact wd b m
        · exact fd b m)
  have wEmpty : w.isEmpty = false := by cases w <;> simp_all
  rcases hex with ⟨rfl, rfl⟩ | ⟨t, rfl, ht⟩
  · rw [List.append_nil] at fractionSpan
    simp only [List.append_nil] at sign wholeSpan ⊢
    simp [parseFloat, sign, wholeSpan, fractionSpan, value, wEmpty, fne]
  · unfold integerText at ht
    rcases hs : splitSign t with ⟨sn, ds⟩
    rw [hs] at ht
    cases hv : digitsValue ds with
    | none => simp [hv] at ht
    | some v =>
      simp [hv] at ht
      simp [parseFloat, sign, wholeSpan, fractionSpan, value, wEmpty, fne, hs, hv, ht]


theorem rx_exponent (exponent : List UInt8)
    (h : exponent = [] ∨ ∃ esign digits, exponent = 101 :: (esign ++ digits) ∧
      (esign = [] ∨ esign = [45]) ∧ digits ≠ [] ∧ ∀ d ∈ digits, 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    ∃ e : Int, (exponent = [] ∧ e = 0) ∨ ∃ t, exponent = 101 :: t ∧ integerText t = some e := by
  rcases h with rfl | ⟨esign, digits, rfl, hs, dne, dd⟩
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · have value := rx_digitsValue dne (fun b m => rx_isDigit (dd b m))
    rcases hs with rfl | rfl
    · obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil dne
      have sp := rx_splitSign_digit r (rx_isDigit (dd d (by simp)))
      exact ⟨_, Or.inr ⟨_, rfl, by simp only [integerText, List.nil_append, sp, value]; rfl⟩⟩
    · exact ⟨_, Or.inr ⟨_, rfl, by simp only [integerText, List.singleton_append, splitSign, value]; rfl⟩⟩

/-- `from_float/1` reads back the text of `float_to_binary(f, [:short])` as a decimal
of the value `binary_to_float/1` reads from it. -/
theorem rt_text (f : FiniteFloat) :
    ∃ (bytes : List UInt8) (neg : Bool) (M : Nat) (K : Int) (m : Nat) (k : Int),
      Erlang.erlang.«float_to_binary/2» (.float f) (.cons (.atom "short") .nil) =
        .ok (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) ∧
      Lynx.Conversions.parseFloat bytes = some (neg, M, K) ∧
      FiniteFloat.ofScientific neg M K = some f ∧
      Elixir.Decimal.«from_float/1» (.float f) = .ok (dec (if neg then -1 else 1) m k) ∧
      (m : Rat) * 10 ^ k = (M : Rat) * 10 ^ K := by
  obtain ⟨sign, whole, fraction, exponent, eq, hsign, wne, wd, -, fne, fd, hexp⟩ :=
    Erlang.erlang.float_to_binary_decimal f
  obtain ⟨neg, rfl⟩ : ∃ neg : Bool, sign = if neg then [45] else [] := by
    rcases hsign with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨e, hex⟩ := rx_exponent exponent hexp
  rw [List.append_assoc] at eq
  have wd' := fun b m => rx_isDigit (wd b m)
  have fd' := fun b m => rx_isDigit (fd b m)
  have parse := rx_parse neg wne wd' fne fd' hex
  have round : FiniteFloat.ofScientific neg ((whole ++ fraction).foldl rx_step 0) (e - fraction.length) =
      some f := by
    have h := Erlang.erlang.binary_to_float_float_to_binary f
    rw [eq, Lynx.Except.ok_bind] at h
    simp only [Erlang.erlang.«binary_to_float/1», rx_toList, parse] at h
    revert h
    cases FiniteFloat.ofScientific neg ((whole ++ fraction).foldl rx_step 0) (e - fraction.length) with
    | none => intro h; cases h
    | some v => intro h; cases h; rfl
  have shortest : Elixir.Decimal.«from_float/1» (.float f) =
      Elixir.Decimal.«shortest_to_decimal/1»
        (rx_bin ((if neg then [45] else []) ++ (whole ++ 46 :: (fraction ++ exponent)))) := by
    have eq2 : Erlang.erlang.«float_to_binary/2» (.float f) (Term.list [.atom "short"]) =
        .ok (rx_bin ((if neg then [45] else []) ++ (whole ++ 46 :: (fraction ++ exponent)))) := eq
    rw [Elixir.Decimal.«from_float/1», Elixir.Decimal.«float_to_shortest/1», eq2, Lynx.Except.ok_bind]
  refine ⟨(if neg then [45] else []) ++ (whole ++ 46 :: (fraction ++ exponent)), neg,
    (whole ++ fraction).foldl rx_step 0, e - fraction.length, ?_⟩
  by_cases z : fraction = [48] ∧ exponent ≠ []
  · obtain ⟨rfl, ne⟩ := z
    obtain ⟨t, rfl, ht⟩ : ∃ t, exponent = 101 :: t ∧ integerText t = some e := by
      rcases hex with ⟨rfl, -⟩ | h
      · exact absurd rfl ne
      · exact h
    refine ⟨whole.foldl rx_step 0, e, eq, parse, round, ?_, ?_⟩
    · rw [shortest]
      exact rx_to_dec neg whole _ wd wne _ _ (rx_frac_0e t e ht _)
    · rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, List.length_singleton]
      generalize List.foldl rx_step 0 whole = W
      have h10 : rx_step W 48 = W * 10 := by simp [rx_step]
      rw [h10, show e = (e - ((1 : Nat) : Int)) + 1 by omega, Rat.zpow_add_one (by decide),
        show e - ((1 : Nat) : Int) + 1 - ((1 : Nat) : Int) = e - ((1 : Nat) : Int) by omega,
        Rat.natCast_mul, Rat.mul_assoc, Rat.mul_comm (10 ^ _)]
      rfl
  · obtain ⟨d, fr, rfl⟩ := List.exists_cons_of_ne_nil fne
    refine ⟨(whole ++ d :: fr).foldl rx_step 0, e - (d :: fr).length, eq, parse, round, ?_, rfl⟩
    rw [shortest]
    refine rx_to_dec neg whole _ wd wne _ _ ?_
    rw [rx_frac_zero d fr exponent fd e hex _ (by rintro ⟨rfl, rfl, h⟩; exact z ⟨rfl, h⟩), List.foldl_append]

end DecimalLaws
