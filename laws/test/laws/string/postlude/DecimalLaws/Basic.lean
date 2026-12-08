module

public import Lynx
public import Elixir.Decimal

@[expose] public section

/-!
Byte-level models shared by the `string` laws. A binary is `bin` of its bytes, decimal digit
runs are read by `val` with `lzc` leading zeros, and `dg` is the text `integer_to_binary/1`
writes for a natural number. `pdc_code` reads a digit run with `parse_digits_count/4`,
keeping the invariant `Inv` on its accumulator.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

def bin (l : List UInt8) : Term := .bitstring ⟨l.toArray⟩ 0 (Term.Bitstring.valid_aligned _)
def isDig (b : UInt8) : Prop := 48 ≤ b.toNat ∧ b.toNat ≤ 57
def lzc : List UInt8 → Nat
  | [] => 0
  | b :: r => if b = 48 then lzc r + 1 else 0
def val (l : List UInt8) : Nat := l.foldl (fun v b => v * 10 + (b.toNat - 48)) 0

/-- The decimal digits of a natural number, as `integer_to_binary/1` writes them. -/
abbrev dg (m : Nat) : List UInt8 := decimalBytes m

theorem dg_eq (m : Nat) :
    dg m = if m < 10 then [UInt8.ofNat (48 + m)] else dg (m / 10) ++ [UInt8.ofNat (48 + m % 10)] := by
  rw [dg, decimalBytes]

theorem dg_digits (m : Nat) : ∀ b ∈ dg m, isDig b := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [dg_eq]
    split
    · intro b hb; simp at hb; subst hb; simp [isDig, UInt8.toNat_ofNat]; omega
    · intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact ih (m / 10) (by omega) b hb
      · have := Nat.mod_lt m (show 10 > 0 by decide)
        simp [isDig, UInt8.toNat_ofNat]; omega

theorem foldl_acc (l : List UInt8) (acc : Nat) :
    l.foldl (fun v b => v * 10 + (b.toNat - 48)) acc =
      acc * 10 ^ l.length + l.foldl (fun v b => v * 10 + (b.toNat - 48)) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x r ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 10 + _), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_assoc, Nat.mul_comm 10, Nat.add_assoc]

theorem val_append (a b : List UInt8) : val (a ++ b) = val a * 10 ^ b.length + val b := by
  simp only [val, List.foldl_append]
  exact foldl_acc b _

theorem val_dg (m : Nat) : val (dg m) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [dg_eq]
    split
    · simp [val, UInt8.toNat_ofNat]; omega
    · rw [val_append, ih (m / 10) (by omega)]
      have := Nat.mod_lt m (show 10 > 0 by decide)
      simp [val, UInt8.toNat_ofNat]; omega

theorem dg_ne_nil (m : Nat) : dg m ≠ [] := by
  rw [dg_eq]; split <;> simp

theorem dg_zero : dg 0 = [48] := by rw [dg_eq]; rfl

theorem dg_len_pos (m : Nat) : 1 ≤ (dg m).length := by
  have := dg_ne_nil m
  cases h : dg m <;> simp_all

theorem dg_lt (m : Nat) : m < 10 ^ (dg m).length := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [dg_eq]
    split
    · simp; omega
    · have := ih (m / 10) (by omega)
      simp only [List.length_append, List.length_singleton, Nat.pow_succ]
      omega

theorem dg_ge (m : Nat) (pos : 0 < m) : 10 ^ ((dg m).length - 1) ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [dg_eq]
    split
    · simp; omega
    · have := ih (m / 10) (by omega) (by omega)
      have := dg_len_pos (m / 10)
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [show (dg (m / 10)).length = (dg (m / 10)).length - 1 + 1 by omega, Nat.pow_succ]
      omega

theorem lzc_le (l : List UInt8) : lzc l ≤ l.length := by
  induction l with
  | nil => simp [lzc]
  | cons b r ih => simp only [lzc]; split <;> simp <;> omega

theorem lzc_append_of_lt (a b : List UInt8) (h : lzc a < a.length) : lzc (a ++ b) = lzc a := by
  induction a with
  | nil => simp at h
  | cons x r ih =>
    simp only [List.cons_append, lzc]
    split
    · simp only [lzc, ‹x = 48›, ↓reduceIte, List.length_cons] at h; rw [ih (by omega)]
    · rfl

theorem lzc_dg (m : Nat) (pos : 0 < m) : lzc (dg m) = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [dg_eq]
    split
    · simp only [lzc]
      have : UInt8.ofNat (48 + m) ≠ 48 := by
        intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
      simp only [this, ↓reduceIte]
    · rw [lzc_append_of_lt _ _ (by rw [ih (m / 10) (by omega) (by omega)]; exact dg_len_pos _)]
      exact ih (m / 10) (by omega) (by omega)

private theorem radixBytes_decimal : ∀ (fuel m : Nat) (digits : List UInt8), m < fuel →
    radixBytes 10 fuel m digits = decimalBytes m ++ digits
  | 0, _, _, small => by omega
  | fuel + 1, m, digits, small => by
    rw [radixBytes, decimalBytes]
    by_cases below : m < 10
    · simp [below, radixDigit, Nat.mod_eq_of_lt below]
    · have rest := radixBytes_decimal fuel (m / 10) (radixDigit (m % 10) :: digits) (by omega)
      simp only [below, ↓reduceIte, rest, List.append_assoc, List.singleton_append]
      simp [radixDigit, Nat.mod_lt m (by decide : 10 > 0)]

theorem integer_to_binary_nat (m : Nat) :
    Erlang.erlang.«integer_to_binary/1» (.integer m) = .ok (bin (dg m)) := by
  simp [Erlang.erlang.«integer_to_binary/1», signedRadix, radixBytes_decimal _ _ _ (Nat.lt_succ_self _), bin]

theorem integer_to_binary_neg (m : Nat) (pos : 0 < m) :
    Erlang.erlang.«integer_to_binary/1» (.integer (-(m : Int))) = .ok (bin (45 :: dg m)) := by
  simp [Erlang.erlang.«integer_to_binary/1», signedRadix, radixBytes_decimal _ _ _ (Nat.lt_succ_self _), bin]
  omega

theorem toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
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

theorem toList_mk (l : List UInt8) : (ByteArray.mk l.toArray).toList = l := by
  rw [ByteArray.toList, toList_loop]; simp

theorem binary_to_integer_digits (ds : List UInt8) (ne : ds ≠ []) (digits : ∀ b ∈ ds, isDig b) :
    Erlang.erlang.«binary_to_integer/1» (bin ds) = .ok (.integer (val ds)) := by
  have isd : ∀ b ∈ ds, isDigit b = true := by
    intro b hb
    have := digits b hb
    simp only [isDig] at this
    simp [isDigit, UInt8.le_iff_toNat_le]; omega
  have split : splitSign ds = (false, ds) := by
    match ds, ne, digits with
    | b :: r, _, digits =>
      have := digits b (by simp)
      simp only [isDig] at this
      unfold splitSign
      split
      · rename_i h; cases h; simp at this
      · rename_i h; cases h; simp at this
      · rfl
  have empty : ds.isEmpty = false := by cases ds <;> simp_all
  simp [Erlang.erlang.«binary_to_integer/1», bin, integerText, toList_mk, split, digitsValue, empty,
    List.all_eq_true.mpr isd, val]

theorem matchTail_bin (l : List UInt8) : Term.Bitstring.matchTail (bin l) (.atom "all") 8 = true := by
  simp [bin, Term.Bitstring.matchTail, Term.Bitstring.bitSize]
  split <;> simp

theorem matchInteger_bin_cons (b : UInt8) (l : List UInt8) :
    Term.Bitstring.matchInteger (bin (b :: l)) (.integer 8) 1 false false = some (.integer b.toNat, bin l) :=
  Term.Bitstring.matchInteger_byte b l _

theorem matchInteger_bin_nil :
    Term.Bitstring.matchInteger (bin []) (.integer 8) 1 false false = none :=
  Term.Bitstring.matchInteger_byte_nil

theorem lzc_snoc (D : List UInt8) (b : UInt8) :
    lzc (D ++ [b]) = if lzc D = D.length ∧ b = 48 then D.length + 1 else lzc D := by
  induction D with
  | nil => simp [lzc]
  | cons d r ih =>
    simp only [List.cons_append, lzc, ih, List.length_cons]
    have := lzc_le r
    by_cases hd : d = 48 <;> by_cases hb : b = 48 <;> by_cases hr : lzc r = r.length <;> simp [hd, hb, hr] <;> omega

theorem val_snoc (D : List UInt8) (b : UInt8) : val (D ++ [b]) = val D * 10 + (b.toNat - 48) := by
  simp [val, List.foldl_append]

theorem val_zeros (D : List UInt8) (h : lzc D = D.length) : val D = 0 := by
  induction D with
  | nil => rfl
  | cons d r ih =>
    simp only [lzc, List.length_cons] at h
    split at h
    · subst d
      simp only [val, List.foldl_cons] at ih ⊢
      simp at ih ⊢; exact ih (by omega)
    · omega

abbrev Inv (D : List UInt8) (acc : Int) : Prop := D.length - lzc D ≤ 17 → acc = val D

theorem pdc_code (ds rest D : List UInt8) (acc : Int)
    (hds : ∀ b ∈ ds, isDig b) (hrest : ∀ b ∈ rest.head?, ¬ isDig b) (inv : Inv D acc) :
    ∃ acc', Elixir.Decimal.«parse_digits_count/4» (bin (ds ++ rest)) (.integer D.length) (.integer (lzc D))
        (.integer acc) =
      .ok (.tuple #[.integer (D ++ ds).length, .integer (lzc (D ++ ds)), .integer acc', bin rest]) ∧
      Inv (D ++ ds) acc' := by
  induction ds generalizing D acc with
  | nil =>
    refine ⟨acc, ?_, by simpa using inv⟩
    rw [Elixir.Decimal.«parse_digits_count/4»]
    cases rest with
    | nil => simp [matchInteger_bin_nil]
    | cons b r =>
      have hb : ¬ isDig b := hrest b (by simp)
      simp only [isDig] at hb
      simp [matchInteger_bin_cons, matchTail_bin]
      have h1 : (b.toNat : Int) ≠ 48 := by omega
      by_cases lo : 48 ≤ (b.toNat : Int)
      · have hi : ¬ (b.toNat : Int) ≤ 57 := by omega
        split
        · rename_i heq; simp at heq; omega
        · simp [lo, hi]
      · split
        · rename_i heq; simp at heq; omega
        · simp [lo]
  | cons b ds ih =>
    have hb : isDig b := hds b (by simp)
    have hds' : ∀ x ∈ ds, isDig x := fun x hx => hds x (by simp [hx])
    have hl := lzc_le D
    simp only [isDig] at hb
    rw [List.cons_append, Elixir.Decimal.«parse_digits_count/4»]
    simp [matchInteger_bin_cons, matchTail_bin]
    by_cases first : b = 48 ∧ lzc D = D.length
    · obtain ⟨rfl, hz⟩ := first
      obtain ⟨acc', h, inv'⟩ := ih (D ++ [48]) acc hds' (by
        intro _; simp [val_snoc, val_zeros D hz]; simp [Inv, hz] at inv; simpa [val_zeros D hz] using inv)
      simp [lzc_snoc, hz] at h
      refine ⟨acc', ?_, by simpa using inv'⟩
      simp [hz, h]
    · have lo : (48:Int) ≤ b.toNat := by omega
      have hi : (b.toNat:Int) ≤ 57 := by omega
      have nz : ¬ (lzc D = D.length ∧ b = 48) := fun h => first ⟨h.2, h.1⟩
      split
      all_goals
        try (rename_i heq
             have hz : ¬ ((D.length:Int) = lzc D) := by
               intro h; apply first; refine ⟨?_, by omega⟩; simp at heq; apply UInt8.toNat_inj.mp; simp; omega
             simp [hz])
        simp only [lo, hi, ↓reduceIte, Except.tryWith]
        by_cases small : (D.length:Int) - lzc D < 17
        · obtain ⟨acc', h, inv'⟩ := ih (D ++ [b]) (acc * 10 + (b.toNat - 48)) hds' (by
            intro hle; simp [lzc_snoc, nz] at hle; rw [inv (by omega), val_snoc]; push_cast; omega)
          simp [lzc_snoc, nz] at h
          refine ⟨acc', ?_, by simpa using inv'⟩
          simp [small, h]
        · obtain ⟨acc', h, inv'⟩ := ih (D ++ [b]) acc hds' (by
            intro hle; simp [lzc_snoc, nz] at hle; omega)
          simp [lzc_snoc, nz] at h
          refine ⟨acc', ?_, by simpa using inv'⟩
          simp [small, h]

theorem mk_append (l r : List UInt8) :
    ByteArray.mk l.toArray ++ ByteArray.mk r.toArray = ByteArray.mk (l ++ r).toArray := by
  apply ByteArray.ext
  simp [ByteArray.data_append]

theorem byte_size_bin (l : List UInt8) : Erlang.erlang.«byte_size/1» (bin l) = .ok (.integer l.length) := by
  simp [bin, Erlang.erlang.«byte_size/1», ByteArray.size]

theorem binary_part_bin (l : List UInt8) (a k : Nat) (h : a + k ≤ l.length) :
    Erlang.erlang.«binary_part/3» (bin l) (.integer a) (.integer k) = .ok (bin ((l.drop a).take k)) := by
  have h' : ((a : Int) + k) ≤ (l.length : Int) := by omega
  have nk : ¬ (k : Int) < 0 := by omega
  simp only [Erlang.erlang.«binary_part/3», bin, ByteArray.size, nk, ↓reduceIte, List.size_toArray]
  rw [ite_eq_left_iff.mpr (fun c => absurd (by omega) c)]
  have ex : (ByteArray.mk l.toArray).extract (a : Int).toNat ((a : Int) + k).toNat =
      ⟨((l.drop a).take k).toArray⟩ := by
    apply ByteArray.ext
    simp [ByteArray.data_extract]
    omega
  simp only [ex]

theorem iodata_bin (l : List UInt8) : iodataBytes (bin l) = some ⟨l.toArray⟩ := by
  simp [bin, iodataBytes]

theorem iodata_nil : iodataBytes .nil = some ⟨#[]⟩ := by simp [iodataBytes]

theorem iolist_bin (l : List UInt8) (h : iodataBytes t = some ⟨l.toArray⟩) :
    Erlang.erlang.«iolist_to_binary/1» t = .ok (bin l) := by
  simp [Erlang.erlang.«iolist_to_binary/1», h, bin]

theorem iodata_cons_bin (l : List UInt8) (t : Term) :
    iodataBytes (.cons (bin l) t) = (iodataBytes t).map (fun r => ⟨l.toArray⟩ ++ r) := by
  simp [iodataBytes, bin]
  cases iodataBytes t <;> rfl

theorem iodata_cons_int (n : Int) (h0 : 0 ≤ n) (hn : n < 256) (t : Term) :
    iodataBytes (.cons (.integer n) t) = (iodataBytes t).map (fun r => ⟨#[UInt8.ofNat n.toNat]⟩ ++ r) := by
  rw [iodataBytes.eq_3, ite_t ⟨h0, by omega⟩]
  cases iodataBytes t <;> rfl

theorem iodata_cons_cons (h1 h2 t : Term) :
    iodataBytes (.cons (.cons h1 h2) t) =
      (iodataBytes (.cons h1 h2)).bind (fun f => (iodataBytes t).map (fun r => f ++ r)) := by
  rw [iodataBytes.eq_4 _ _ (by intro _ h; cases h)]
  cases iodataBytes (.cons h1 h2) <;> cases iodataBytes t <;> rfl

set_option maxRecDepth 10000 in
theorem pow10_small (n : Nat) (h : n ≤ 104) :
    Elixir.Decimal.«pow10/1» (.integer n) = .ok (.integer (10 ^ n)) := by
  rw [Elixir.Decimal.«pow10/1».eq_def]
  repeat (rcases n with _ | n; · rfl)
  omega

theorem pow10_code (n : Nat) : Elixir.Decimal.«pow10/1» (.integer n) = .ok (.integer (10 ^ n)) := by
  by_cases small : n ≤ 104
  · exact pow10_small n small
  · have ih := pow10_code (n / 2)
    rw [Elixir.Decimal.«pow10/1».eq_def]
    repeat (split <;> (try (rename_i h; simp at h; omega)))
    simp only [Lynx.Except.guard, Erlang.erlang.«>/2_integers»]
    have hb : (104 : Int) < n := by omega
    have ih' : Elixir.Decimal.«pow10/1» (.integer ((n : Int) / 2)) = .ok (.integer (10 ^ (n / 2))) := by
      rw [show ((n : Int) / 2) = ((n / 2 : Nat) : Int) by omega]; exact ih
    have band := Erlang.erlang.«band/2_mask» (n : Int) 1 (by omega)
    simp at band
    simp [hb, Erlang.erlang.«bsr/2», Int.shiftRight_eq_div_pow, band, ih']
    by_cases odd : (n : Int) % 2 = 1
    · have e : n = n / 2 + n / 2 + 1 := by omega
      simp only [odd, ite_true]
      simp
      conv => rhs; rw [e]
      rw [Int.pow_succ, Int.pow_add]
    · have e : n = n / 2 + n / 2 := by omega
      simp only [odd, ite_false]
      conv => rhs; rw [e]
      rw [Int.pow_add]
termination_by n
decreasing_by omega

end DecimalLaws
