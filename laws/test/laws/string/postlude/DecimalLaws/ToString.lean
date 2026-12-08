module

public import DecimalLaws.Digits

@[expose] public section

/-!
`to_string/1` of a finite decimal, as the bytes `sgnB s ++ body c e`: the coefficient digits,
with a point inside them, a `0.` prefix, or an `E` exponent, as `do_to_string/2` places them.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

/-- A `%Decimal{}` struct as the laws build it. -/
def dec (s c e : Int) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Decimal"), (.atom "sign", .integer s), (.atom "coef", .integer c),
    (.atom "exp", .integer e)]

theorem dg_len_le (m k : Nat) (hk : 1 ≤ k) (h : m < 10 ^ k) : (dg m).length ≤ k := by
  rcases Nat.eq_zero_or_pos m with z | p
  · subst z; simp [dg_zero]; omega
  · have := dg_ge m p
    rcases Nat.lt_or_ge k (dg m).length with h' | h'
    · have := pow_mono k ((dg m).length - 1) (by omega); omega
    · exact h'

theorem check_code (s : Int) (c : Nat) (e : Int) (hc : c < 10 ^ 34) (he : -6144 ≤ e ∧ e ≤ 6144) :
    Elixir.Decimal.«check_to_string_max_digits!/3» (dec s c e) (.atom "scientific") (.integer 6178) =
      .ok (.atom "nil") := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  simp [Elixir.Decimal.«check_to_string_max_digits!/3», Elixir.Decimal.«to_string_digit_count/2», dec,
    Term.getMapKeys, coef_length_code c hc]
  by_cases e0 : e = 0
  · simp (disch := omega) [e0, ite_f]
  have far : ∀ (adj : Int), -6177 ≤ adj → adj ≤ 6177 →
      (do
        let _14 ← Elixir.Decimal.«integer_digit_count/1» (Term.integer adj)
        Erlang.erlang.«+/2» (Term.integer ↑(dg c).length) _14) =
        Except.ok (Term.integer ((dg c).length + (dg adj.natAbs).length)) := by
    intro adj a1 a2
    have : adj.natAbs < 10 ^ 34 := by omega
    simp [Elixir.Decimal.«integer_digit_count/1», Erlang.erlang.«abs/1», coef_length_code _ this]
  have hfar := dg_len_le (e + (dg c).length - 1).natAbs 4 (by decide) (by omega)
  by_cases near : e < 0 ∧ -6 ≤ e + (dg c).length - 1
  · by_cases d0 : 0 < (dg c).length + e <;>
      simp (disch := omega) [ite_t, ite_f, Elixir.Decimal.«normal_digit_count/2»]
  · by_cases neg : e < 0
    · simp (disch := omega) only [ite_t, ite_f]
      rw [far _ (by omega) (by omega)]
      simp (disch := omega) [ite_f]
    · simp (disch := omega) only [ite_t, ite_f]
      rw [far _ (by omega) (by omega)]
      simp (disch := omega) [ite_f]

theorem binary_part_int (l : List UInt8) (a k : Int) (ha : 0 ≤ a) (hk : 0 ≤ k) (h : a + k ≤ l.length) :
    Erlang.erlang.«binary_part/3» (bin l) (.integer a) (.integer k) = .ok (bin ((l.drop a.toNat).take k.toNat)) := by
  have := binary_part_bin l a.toNat k.toNat (by omega)
  rwa [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hk] at this

theorem zeroes_code (k : Int) (h0 : 0 ≤ k) (h1 : k < 2 ^ 20) :
    Elixir.Decimal.«zeroes/1» (.integer k) = .ok (bin (List.replicate k.toNat 48)) := by
  unfold Elixir.Decimal.«zeroes/1»
  split
  · rename_i h; cases h; rfl
  · rename_i h
    have k0 : k ≠ 0 := fun e => h (by rw [e])
    have := Erlang.binary.copy_count [48] k.toNat (by omega) (Or.inr (Or.inr (by simp; omega)))
    rw [Int.toNat_of_nonneg h0] at this
    rw [this, bin]
    congr
    induction k.toNat with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]

/-- The text of `integer_to_binary/1`. -/
def itb (a : Int) : List UInt8 := if a < 0 then 45 :: dg a.natAbs else dg a.natAbs

theorem integer_to_binary_int (a : Int) : Erlang.erlang.«integer_to_binary/1» (.integer a) = .ok (bin (itb a)) := by
  by_cases h : a < 0
  · have := integer_to_binary_neg a.natAbs (by omega)
    rw [show -(a.natAbs : Int) = a by omega] at this
    simp [this, itb, h]
  · have := integer_to_binary_nat a.natAbs
    rw [show (a.natAbs : Int) = a by omega] at this
    simp [this, itb, h]

theorem integer_to_decimal_binary_code (c : Nat) (hc : c < 10 ^ 34) :
    Elixir.Decimal.«integer_to_decimal_binary/1» (.integer c) = .ok (bin (dg c)) := by
  rw [Elixir.Decimal.«integer_to_decimal_binary/1»]
  simp (disch := omega) only [Erlang.erlang.«</2_integers», ite_t, Lynx.Except.guard_eq,
    Lynx.Except.tryWith_ok, Term.true, integer_to_binary_nat]

theorem iodata_cons_raw (l : List UInt8) (v : Term.Bitstring.Valid ⟨l.toArray⟩ 0) (t : Term) :
    iodataBytes (.cons (.bitstring ⟨l.toArray⟩ 0 v) t) = (iodataBytes t).map (fun r => ⟨l.toArray⟩ ++ r) :=
  iodata_cons_bin l t

theorem iodata_cons_nil (t : Term) : iodataBytes (.cons .nil t) = (iodataBytes t).map (fun r => ⟨#[]⟩ ++ r) := by
  rw [iodataBytes.eq_4 _ _ (by intro _ h; cases h), iodataBytes.eq_1]
  cases iodataBytes t <;> rfl

def sgnB (s : Int) : List UInt8 := if s = -1 then [45] else []

/-- The text `do_to_string/2` writes for `:normal` with a non-positive exponent, without the sign. -/
def nbody (c : Nat) (e : Int) : List UInt8 :=
  let ds := dg c
  if e = 0 then ds
  else if ds.length ≤ e.natAbs then [48, 46] ++ List.replicate (e.natAbs - ds.length) 48 ++ ds
  else ds.take (ds.length - e.natAbs) ++ [46] ++ ds.drop (ds.length - e.natAbs)

def body (c : Nat) (e : Int) : List UInt8 :=
  let ds := dg c
  let adj := e + ds.length - 1
  if e = 0 then ds
  else if e < 0 ∧ -6 ≤ adj then
    if ds.length ≤ e.natAbs then [48, 46] ++ List.replicate (e.natAbs - ds.length) 48 ++ ds
    else ds.take (ds.length - e.natAbs) ++ [46] ++ ds.drop (ds.length - e.natAbs)
  else
    (if 1 < ds.length then ds.take 1 ++ [46] ++ ds.drop 1 else ds) ++ [69] ++
      (if 0 ≤ e then [43] else []) ++ itb adj

theorem body_near (c : Nat) (e : Int) (h : e = 0 ∨ (e < 0 ∧ -6 ≤ e + (dg c).length - 1)) :
    body c e = nbody c e := by
  rcases h with e0 | near
  · simp [body, nbody, e0]
  · have e0 : e ≠ 0 := by omega
    simp only [body, nbody, e0, near, and_self, ↓reduceIte]

-- The cases share one simp set, and each case uses only part of it.
set_option linter.unusedSimpArgs false in
theorem do_to_string_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (hc : c < 10 ^ 34)
    (he : -6144 ≤ e ∧ e ≤ 6144) :
    Elixir.Decimal.«do_to_string/2» (dec s c e) (.atom "scientific") = .ok (bin (sgnB s ++ body c e)) := by
  have L1 := dg_len_pos c
  have L2 : (dg c).length ≤ 34 := dg_len_le c 34 (by decide) hc
  rw [Elixir.Decimal.«do_to_string/2».eq_def]
  simp [dec, Term.getMapKeys, integer_to_decimal_binary_code c hc, byte_size_bin]
  have hl := dg_digits c
  rcases hs with rfl | rfl
  all_goals
    simp only [sgnB, body]
    by_cases e0 : e = 0
    · simp (disch := omega) [e0, ite_t, ite_f]
      apply iolist_bin
      simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, mk_append]
    by_cases near : e < 0 ∧ -6 ≤ e + (dg c).length - 1
    · by_cases zs : (dg c).length ≤ e.natAbs
      · have k : (-((dg c).length : Int) + e.natAbs).toNat = e.natAbs - (dg c).length := by omega
        simp (disch := omega) [e0, near, zs, ite_t, ite_f, zeroes_code, Erlang.erlang.«abs/1»]
        apply iolist_bin
        simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, iodata_cons_raw,
          mk_append, k]
        apply ByteArray.ext
        simp [ByteArray.data_append]
      · have k1 : (((dg c).length : Int) + e).toNat = (dg c).length - e.natAbs := by omega
        have k2 : (((dg c).length : Int) - ((dg c).length + e)).toNat = e.natAbs := by omega
        simp (disch := omega) [e0, near, zs, ite_t, ite_f, binary_part_int, Erlang.erlang.«abs/1»]
        apply iolist_bin
        simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, iodata_cons_raw,
          mk_append, k1, k2]
        apply List.take_of_length_le
        simp; omega
    · by_cases one : 1 < (dg c).length <;> by_cases pe : 0 ≤ e <;>
        simp (disch := omega) [e0, near, one, pe, ite_t, ite_f, binary_part_int, integer_to_binary_int] <;>
        apply iolist_bin <;>
        simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, iodata_cons_raw,
          iodata_cons_nil, mk_append] <;>
        simp [List.take_of_length_le]

theorem to_string_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (e : Int) (hc : c < 10 ^ 34)
    (he : -6144 ≤ e ∧ e ≤ 6144) :
    Elixir.Decimal.«to_string/1» (dec s c e) = .ok (bin (sgnB s ++ body c e)) := by
  have keys : Term.getMapKeys [.atom "__struct__"] (dec s c e) = [.atom "Elixir.Decimal"] := by
    simp [dec, Term.getMapKeys]
  simp [Elixir.Decimal.«to_string/1», Elixir.Decimal.«to_string/2», keys, check_code s c e hc he,
    do_to_string_code s hs c e hc he]

end DecimalLaws
