module

public import DecimalLaws.Basic
public import Elixir.Decimal.StringLawsTest

@[expose] public section

/-!
The helpers of the `string` laws on the terms their requirements admit: `digits?/1` and `rest?/1`
hold only of binaries, which `bin` writes, and `value/2`, `significant/1` and `text/6` read them.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem bitstring_bin (bytes : ByteArray) (v : Term.Bitstring.Valid bytes 0) :
    Term.bitstring bytes 0 v = bin bytes.data.toList := by
  cases bytes; simp [bin]

theorem bin_lit (l : List UInt8) (v : Term.Bitstring.Valid ⟨l.toArray⟩ 0) :
    Term.bitstring ⟨l.toArray⟩ 0 v = bin l := rfl

theorem matchEnd_bin_nil : Term.Bitstring.matchEnd (bin []) = true := rfl

theorem matchEnd_bin_cons (b : UInt8) (l : List UInt8) : Term.Bitstring.matchEnd (bin (b :: l)) = false :=
  Term.Bitstring.matchEnd_byte b l _

theorem unaligned_size (bytes : ByteArray) (last : Fin 8) (v : Term.Bitstring.Valid bytes last)
    (hl : last ≠ 0) : Term.Bitstring.bitSize bytes last = (bytes.size - 1) * 8 + last.val ∧ bytes.size ≠ 0 := by
  have ne : bytes.size ≠ 0 := fun h => hl (v.1 h)
  simp [Term.Bitstring.bitSize, ne, hl]

theorem unaligned_end (bytes : ByteArray) (last : Fin 8) (v : Term.Bitstring.Valid bytes last)
    (hl : last ≠ 0) : Term.Bitstring.matchEnd (.bitstring bytes last v) = false := by
  obtain ⟨h, _⟩ := unaligned_size bytes last v hl
  have : last.val ≠ 0 := fun e => hl (Fin.ext e)
  simp [Term.Bitstring.matchEnd, h]
  omega

theorem unaligned_tail (bytes : ByteArray) (last : Fin 8) (v : Term.Bitstring.Valid bytes last)
    (hl : last ≠ 0) (x r : Term)
    (h : Term.Bitstring.matchInteger (.bitstring bytes last v) (.integer 8) 1 false false = some (x, r)) :
    Term.Bitstring.matchTail r (.atom "all") 8 = false := by
  obtain ⟨hs, _⟩ := unaligned_size bytes last v hl
  have : last.val ≠ 0 := fun e => hl (Fin.ext e)
  have := last.isLt
  simp only [Term.Bitstring.matchInteger] at h
  simp at h
  obtain ⟨hw, -, rfl⟩ := h
  simp only [Term.Bitstring.ofBits, Term.Bitstring.matchTail, Term.Bitstring.pack_bitSize]
  simp [Term.Bitstring.toBits, hs] at hw ⊢
  omega

open Elixir.Decimal.StringLawsTest

theorem digits_bin (l : List UInt8) (h : «digits?/1» (bin l) = .ok (.atom "true")) : ∀ b ∈ l, isDig b := by
  induction l with
  | nil => simp
  | cons b r ih =>
    rw [«digits?/1»] at h
    simp [matchEnd_bin_cons, matchInteger_bin_cons, matchTail_bin] at h
    by_cases lo : (48 : Int) ≤ b.toNat <;> by_cases hi : (b.toNat : Int) ≤ 57 <;>
      simp [lo, hi] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [isDig]; omega
    · exact ih h x hx

theorem digits_spec (t : Term) (h : «digits?/1» t = .ok (.atom "true")) :
    ∃ l, t = bin l ∧ ∀ b ∈ l, isDig b := by
  cases t with
  | bitstring bytes last v =>
    by_cases hl : last = 0
    · subst hl
      rw [bitstring_bin] at h ⊢
      exact ⟨_, rfl, digits_bin _ h⟩
    · exfalso
      rw [«digits?/1»] at h
      simp only [unaligned_end bytes last v hl] at h
      cases hm : Term.Bitstring.matchInteger (.bitstring bytes last v) (.integer 8) 1 false false with
      | none => simp [hm] at h
      | some p =>
        obtain ⟨x, r⟩ := p
        simp [hm, unaligned_tail bytes last v hl x r hm] at h
  | _ => rw [«digits?/1»] at h; simp [Term.Bitstring.matchEnd, Term.Bitstring.matchInteger] at h

theorem rest_bin (l : List UInt8) (h : «rest?/1» (bin l) = .ok (.atom "true")) :
    ∀ b ∈ l.head?, ¬ isDig b ∧ b ≠ 46 ∧ b ≠ 101 ∧ b ≠ 69 := by
  cases l with
  | nil => simp
  | cons b r =>
    rw [«rest?/1»] at h
    simp [matchEnd_bin_cons, matchInteger_bin_cons, matchTail_bin] at h
    intro x hx
    simp at hx
    rw [← hx]
    simp only [isDig]
    by_cases lo : (48 : Int) ≤ b.toNat <;> by_cases hi : (b.toNat : Int) ≤ 57 <;> simp [lo, hi] at h
    all_goals
      by_cases e1 : (b.toNat : Int) = 46 <;> by_cases e2 : (b.toNat : Int) = 101 <;>
        by_cases e3 : (b.toNat : Int) = 69 <;> simp [e1, e2, e3] at h
    all_goals
      refine ⟨by omega, ?_, ?_, ?_⟩ <;> intro e <;> simp [e] at e1 e2 e3

theorem rest_spec (t : Term) (h : «rest?/1» t = .ok (.atom "true")) :
    ∃ l, t = bin l ∧ ∀ b ∈ l.head?, ¬ isDig b ∧ b ≠ 46 ∧ b ≠ 101 ∧ b ≠ 69 := by
  cases t with
  | bitstring bytes last v =>
    by_cases hl : last = 0
    · subst hl
      rw [bitstring_bin] at h ⊢
      exact ⟨_, rfl, rest_bin _ h⟩
    · exfalso
      rw [«rest?/1»] at h
      simp only [unaligned_end bytes last v hl] at h
      cases hm : Term.Bitstring.matchInteger (.bitstring bytes last v) (.integer 8) 1 false false with
      | none => simp [hm] at h
      | some p =>
        obtain ⟨x, r⟩ := p
        simp [hm, unaligned_tail bytes last v hl x r hm] at h
  | _ => rw [«rest?/1»] at h; simp [Term.Bitstring.matchEnd, Term.Bitstring.matchInteger] at h

theorem eq_bin_of_compareExact (a : Term) (l : List UInt8)
    (h : Term.compareExact (Term.fuel a (bin l)) a (bin l) = .eq) : a = bin l := by
  obtain ⟨other, ob, ov, rfl⟩ := Term.bitstring_compareExact_eq _ _ _ a (Term.compareExact_eq_symm h)
  rw [Term.compareExact_step] at h
  simp [Term.Compare.compareStep, bin] at h
  obtain ⟨rfl, rfl⟩ := Term.Bitstring.eq_of_toBits_eq ov (Term.Bitstring.valid_aligned _) h
  rfl

theorem sign_spec (s : Term)
    (h : Term.isMember s [bin [], bin [43], bin [45]] = .atom "true") :
    ∃ S : List UInt8, s = bin S ∧ (S = [] ∨ S = [43] ∨ S = [45]) := by
  simp only [Term.isMember_cons, Term.isMember_nil] at h
  split at h
  · exact ⟨[], eq_bin_of_compareExact _ _ ‹_›, by simp⟩
  split at h
  · exact ⟨[43], eq_bin_of_compareExact _ _ ‹_›, by simp⟩
  split at h
  · exact ⟨[45], eq_bin_of_compareExact _ _ ‹_›, by simp⟩
  simp at h

theorem binarySegment_bin (l : List UInt8) :
    Term.Bitstring.binarySegment (bin l) (.atom "all") 8 = .ok (bin l) := by
  simp [Term.Bitstring.binarySegment, bin, Term.Bitstring.bitSize]
  split <;> simp

theorem append_bin (a b : List UInt8) : Term.Bitstring.append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [Term.Bitstring.append, bin, mk_append]

theorem value_bin (l : List UInt8) (hl : ∀ b ∈ l, isDig b) (a : Int) :
    «value/2» (bin l) (.integer a) = .ok (.integer (a * 10 ^ l.length + val l)) := by
  induction l generalizing a with
  | nil =>
    rw [«value/2»]; simp [matchEnd_bin_nil, val]
  | cons b r ih =>
    have hb := hl b (by simp)
    simp only [isDig] at hb
    rw [«value/2»]
    simp [matchEnd_bin_cons, matchInteger_bin_cons, matchTail_bin]
    rw [ih (fun x hx => hl x (by simp [hx]))]
    simp only [val, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
    rw [foldl_acc r (b.toNat - 48)]
    have e : ((b.toNat - 48 : Nat) : Int) = (b.toNat : Int) - 48 := by omega
    simp only [Except.ok.injEq, Term.integer.injEq]
    push_cast [e]
    grind

theorem significant_bin (l : List UInt8) :
    «significant/1» (bin l) = .ok (.integer (l.length - lzc l : Nat)) := by
  induction l with
  | nil => rw [«significant/1»]; simp [matchInteger_bin_nil, byte_size_bin, lzc]
  | cons b r ih =>
    rw [«significant/1»]
    simp [matchInteger_bin_cons, matchTail_bin]
    have := lzc_le r
    split
    · rename_i h
      simp at h
      have hb : b = 48 := UInt8.toNat_inj.mp (by simp; omega)
      simp [ih, lzc, hb]
    · rename_i h
      have hb : b ≠ 48 := by intro e; subst e; exact h rfl
      simp [byte_size_bin, lzc, hb]

theorem eq_bins (a b : List UInt8) :
    Erlang.erlang.«==/2» (bin a) (bin b) = .ok (if a = b then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2», bin, Term.binary_compare_eq]

theorem ne_bins (a b : List UInt8) :
    Erlang.erlang.«/=/2» (bin a) (bin b) = .ok (if a = b then Term.false else Term.true) := by
  simp [Erlang.erlang.«/=/2», bin, Term.binary_compare_eq]

theorem member_spec (s : Term) (ls : List (List UInt8))
    (h : Term.isMember s (ls.map bin) = .atom "true") : ∃ S ∈ ls, s = bin S := by
  induction ls with
  | nil => simp at h
  | cons l ls ih =>
    simp only [List.map_cons, Term.isMember_cons] at h
    split at h
    · exact ⟨l, by simp, eq_bin_of_compareExact _ _ ‹_›⟩
    · obtain ⟨S, hS, e⟩ := ih h
      exact ⟨S, by simp [hS], e⟩

/-- An exponent `{marker, sign, digits}` the laws admit, with its text and its value. -/
inductive Expo : Term → List UInt8 → Int → Prop
  | none : Expo (.atom "nil") [] 0
  | some (m : UInt8) (sg E : List UInt8) (hm : m = 101 ∨ m = 69) (hs : sg = [] ∨ sg = [43] ∨ sg = [45])
      (hE : E ≠ []) (dE : ∀ b ∈ E, isDig b) :
      Expo (.tuple #[bin [m], bin sg, bin E]) (m :: sg ++ E) (if sg = [45] then -(val E : Int) else val E)

theorem expo_spec (t : Term) (h : «exponent?/1» t = .ok (.atom "true")) : ∃ X ev, Expo t X ev := by
  unfold «exponent?/1» at h
  split at h
  · exact ⟨_, _, .none⟩
  · rename_i m sg ds
    simp only [Lynx.Except.andAlso_eq_true, Except.ok.injEq] at h
    obtain ⟨⟨⟨hm, hs⟩, hd⟩, hn⟩ := h
    obtain ⟨M, hM, rfl⟩ := member_spec m [[101], [69]] hm
    obtain ⟨S, hS, rfl⟩ := member_spec sg [[], [43], [45]] hs
    obtain ⟨E, rfl, dE⟩ := digits_spec ds hd
    replace hn : Erlang.erlang.«/=/2» (bin E) (bin []) = .ok (.atom "true") := hn
    rw [ne_bins] at hn
    have hE : E ≠ [] := by intro e; simp [e] at hn
    simp at hM hS
    rcases hM with rfl | rfl
    · exact ⟨_, _, .some 101 S E (by simp) hS hE dE⟩
    · exact ⟨_, _, .some 69 S E (by simp) hS hE dE⟩
  · simp at h

theorem exponent_nosign (m : UInt8) (sg E : List UInt8) (hs : sg = [] ∨ sg = [43]) :
    «exponent/1» (.tuple #[bin [m], bin sg, bin E]) = «value/2» (bin E) (.integer 0) := by
  rcases hs with rfl | rfl <;> rfl

theorem exponent_minus (m : UInt8) (E : List UInt8) :
    «exponent/1» (.tuple #[bin [m], bin [45], bin E]) =
      (do let n ← «value/2» (bin E) (.integer 0); Erlang.erlang.«-/1» n) := by
  rfl

theorem expo_code {t : Term} {X : List UInt8} {ev : Int} (h : Expo t X ev) :
    «exponent/1» t = .ok (.integer ev) ∧ «exponent_text/1» t = .ok (bin X) := by
  cases h with
  | none => exact ⟨rfl, rfl⟩
  | some m sg E hm hs hE dE =>
    have v := value_bin E dE 0
    simp only [Int.zero_mul, Int.zero_add] at v
    refine ⟨?_, by simp [«exponent_text/1», binarySegment_bin, append_bin, Except.bind]⟩
    rcases hs with rfl | rfl | rfl
    · rw [exponent_nosign m [] E (by simp), v]; simp
    · rw [exponent_nosign m [43] E (by simp), v]; simp
    · rw [exponent_minus, v]; simp [Erlang.erlang.«-/1»]

/-- A boolean as a term. -/
def boolT (d : Bool) : Term := if d then .atom "true" else .atom "false"

theorem boolean_spec (t : Term) (h : Erlang.erlang.«is_boolean/1» t = .ok (.atom "true")) : ∃ d, t = boolT d := by
  cases t with
  | atom n =>
    by_cases h1 : n = "true"
    · exact ⟨true, by simp [boolT, h1]⟩
    by_cases h2 : n = "false"
    · exact ⟨false, by simp [boolT, h2]⟩
    simp [Erlang.erlang.«is_boolean/1», h1, h2, Term.false] at h
  | _ => simp [Erlang.erlang.«is_boolean/1», Term.false] at h

theorem syntax_spec (sign int dot frac exp rest : Term)
    (h : «syntax?/6» sign int dot frac exp rest = .ok (.atom "true")) :
    ∃ (S I F R : List UInt8) (d : Bool) (X : List UInt8) (ev : Int),
      sign = bin S ∧ int = bin I ∧ dot = boolT d ∧ frac = bin F ∧ rest = bin R ∧ Expo exp X ev ∧
      (S = [] ∨ S = [43] ∨ S = [45]) ∧ (∀ b ∈ I, isDig b) ∧ (∀ b ∈ F, isDig b) ∧ (d = false → F = []) ∧
      I ++ F ≠ [] ∧ (∀ b ∈ R.head?, ¬ isDig b ∧ b ≠ 46 ∧ b ≠ 101 ∧ b ≠ 69) := by
  simp only [«syntax?/6», Lynx.Except.andAlso_eq_true, Except.ok.injEq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hi⟩, hb⟩, hf⟩, ho⟩, hn⟩, he⟩, hr⟩ := h
  obtain ⟨S, hS, rfl⟩ := member_spec sign [[], [43], [45]] hs
  obtain ⟨I, rfl, dI⟩ := digits_spec int hi
  obtain ⟨F, rfl, dF⟩ := digits_spec frac hf
  obtain ⟨R, rfl, dR⟩ := rest_spec rest hr
  obtain ⟨X, ev, hX⟩ := expo_spec exp he
  simp only [binarySegment_bin, append_bin, Except.bind] at hn
  replace hn : Erlang.erlang.«/=/2» (bin (I ++ F)) (bin []) = .ok (.atom "true") := hn
  rw [ne_bins] at hn
  have ne : I ++ F ≠ [] := by intro e; simp [e] at hn
  obtain ⟨d, rfl⟩ := boolean_spec dot hb
  cases d
  · change Lynx.Except.orElse (.ok (.atom "false")) (Erlang.erlang.«==/2» (bin F) (bin [])) true = _ at ho
    rw [Lynx.Except.orElse_false, eq_bins] at ho
    have F0 : F = [] := by
      by_cases c : F = []
      · exact c
      · simp [c, Term.false] at ho
    exact ⟨S, I, F, R, false, X, ev, rfl, rfl, rfl, rfl, rfl, hX, by simpa using hS, dI, dF, fun _ => F0, ne, dR⟩
  · exact ⟨S, I, F, R, true, X, ev, rfl, rfl, rfl, rfl, rfl, hX, by simpa using hS, dI, dF, by simp, ne, dR⟩

theorem text_code (S I F R X : List UInt8) (d : Bool) (exp : Term) (ev : Int) (hX : Expo exp X ev) :
    «text/6» (bin S) (bin I) (boolT d) (bin F) exp (bin R) =
      .ok (bin (S ++ I ++ (if d then [46] else []) ++ F ++ X ++ R)) := by
  have hx := (expo_code hX).2
  cases d <;> simp [«text/6», boolT, hx, bin_lit, binarySegment_bin, append_bin, Except.bind]

end DecimalLaws
