module

public import DecimalLaws.Wellformed
public import DecimalLaws.Pow10

@[expose] public section

/-!
`parse/1` on an integer of more than 34 significant digits, without fraction digits: the integer is
the digits `Q ++ [b]`, ending in a nonzero digit `b`, followed by `z` zeros, and
`parse_integer_trailing_zeros/6` moves at most 6144 of the zeros into the exponent. That proves the
`parse_integer_trailing_zeros` law.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem ctz_gen (L : List UInt8) (z : Nat) (b : UInt8) (hb : b ≠ 48) (hz : z < L.length)
    (hzero : ∀ k (h : k < z), L[L.length - k - 1]'(by omega) = 48)
    (hlast : L[L.length - z - 1]'(by omega) = b) :
    ∀ k, k ≤ min z 6144 →
      Elixir.Decimal.«count_trailing_zeros/3» (bin L) (.integer k) (.integer 6144) =
        .ok (.integer (min z 6144 : Nat)) := by
  intro k hk
  obtain ⟨n, hn⟩ : ∃ n, n = min z 6144 - k := ⟨_, rfl⟩
  induction n generalizing k with
  | zero =>
    have e : k = min z 6144 := by omega
    subst e
    rw [Elixir.Decimal.«count_trailing_zeros/3».eq_def]
    by_cases big : 6144 ≤ z
    · have m : min z 6144 = 6144 := by omega
      simp [byte_size_bin, m, Erlang.erlang.«=:=/2»]
    · have m : min z 6144 = z := by omega
      have ix : (L.length : Int) - z - 1 = ((L.length - z - 1 : Nat) : Int) := by omega
      have nz : ¬ ((z : Int) = 6144) := by omega
      simp [byte_size_bin, m, ix, hz, nz, Erlang.erlang.«=:=/2»]
      have hb' : ¬ ((b.toNat : Int) = 48) := fun e => hb (UInt8.toNat_inj.mp (by simp; omega))
      simp [bin, Erlang.binary.at_binary _ _ (show L.length - z - 1 < L.length by omega), hlast, hb']
  | succ n ih =>
    rw [Elixir.Decimal.«count_trailing_zeros/3».eq_def]
    have ix : (L.length : Int) - k - 1 = ((L.length - k - 1 : Nat) : Int) := by omega
    have nk : ¬ ((k : Int) = 6144) := by omega
    have lk : (k : Int) < L.length := by omega
    simp [byte_size_bin, ix, lk, nk, Erlang.erlang.«=:=/2»]
    simp [bin, Erlang.binary.at_binary _ _ (show L.length - k - 1 < L.length by omega), hzero k (by omega)]
    have := ih (k + 1) (by omega) (by omega)
    simpa [bin] using this

theorem ctz_code (Q : List UInt8) (b : UInt8) (hb : b ≠ 48) (z : Nat) :
    Elixir.Decimal.«count_trailing_zeros/3» (bin (Q ++ [b] ++ List.replicate z 48)) (.integer 0) (.integer 6144) =
      .ok (.integer (min z 6144 : Nat)) := by
  have := ctz_gen (Q ++ [b] ++ List.replicate z 48) z b hb (by simp; omega)
    (fun k hk => by
      rw [List.getElem_append_right (by simp; omega)]
      simp)
    (by
      rw [List.getElem_append_left (by simp; omega)]
      simp [show Q.length + (z + 1) - z - 1 = Q.length by omega])
    0 (by omega)
  simpa using this

/-- An integer digit run with a nonzero digit is a run ending in a nonzero digit `b`, followed by
its trailing zeros. -/
theorem tz_split (I : List UInt8) (h : lzc I < I.length) :
    ∃ Q b z, I = Q ++ [b] ++ List.replicate z 48 ∧ b ≠ 48 := by
  have sp := lzc_split I.reverse
  by_cases lt : lzc I.reverse < I.reverse.length
  · obtain ⟨b, r, hd, hb⟩ := lzc_drop_head I.reverse lt
    refine ⟨r.reverse, b, lzc I.reverse, ?_, hb⟩
    rw [hd] at sp
    have := congrArg List.reverse sp
    simpa using this
  · have e : lzc I.reverse = I.reverse.length := by have := lzc_le I.reverse; omega
    rw [e, List.drop_length, List.append_nil] at sp
    have := congrArg List.reverse sp
    simp only [List.reverse_reverse, List.reverse_replicate] at this
    have l := lzc_replicate I.reverse.length []
    rw [← this] at l
    simp [lzc] at l
    omega

theorem val_rep (P : List UInt8) (z : Nat) : val (P ++ List.replicate z 48) = val P * 10 ^ z := by
  rw [val_append, val_zeros (List.replicate z 48) (by have := lzc_replicate z []; simpa [lzc] using this)]
  simp

theorem val_last (Q : List UInt8) (b : UInt8) (hb : b ≠ 48) (db : isDig b) : val (Q ++ [b]) % 10 ≠ 0 := by
  rw [val_snoc]
  simp only [isDig] at db
  have : b.toNat ≠ 48 := fun e => hb (UInt8.toNat_inj.mp (by simpa using e))
  omega

open Elixir.Decimal.StringLawsTest in
theorem trailing_zeros_code (v : Nat) (hv : v % 10 ≠ 0) (z : Nat) :
    «trailing_zeros/1» (.integer (v * 10 ^ z : Nat)) = .ok (.integer z) := by
  induction z with
  | zero =>
    have p : 0 < v := by omega
    have m : ¬ ((v : Int) % 10 = 0) := by omega
    rw [«trailing_zeros/1».eq_def]
    simp [p, m]
  | succ z ih =>
    have e : v * 10 ^ (z + 1) = v * 10 ^ z * 10 := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e]
    have p : 0 < v * 10 ^ z := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    generalize v * 10 ^ z = w at ih p
    rw [«trailing_zeros/1».eq_def]
    have p' : (0 : Int) < (w : Int) * 10 := by omega
    simp [p', ih]
    omega

/-- What `parse_exp/3` returns for the exponent `x` with the rest `R`. -/
def tzExp (x : Int) (R : List UInt8) : Term :=
  if -6144 ≤ x ∧ x ≤ 6144 then .tuple #[.atom "ok", .integer x, bin R] else .atom "error"

theorem no_exp_neg (r : Term) (t : Nat) (ht : t ≤ 6144) :
    Elixir.Decimal.«no_exp/3» r (.integer (-(t : Int))) (.integer 6144) = .ok (.tuple #[.atom "ok", .integer t, r]) := by
  simp (disch := omega) [Elixir.Decimal.«no_exp/3», Elixir.Decimal.«within_exponent_limit?/2»,
    Erlang.erlang.«abs/1», ite_t]
  rfl

theorem exp_value_neg (E R : List UInt8) (acc : Int) (neg : Bool) (t : Nat)
    (dE : ∀ b ∈ E, isDig b) (inv : Inv E acc) :
    Elixir.Decimal.«exp_value/8» (bin (E ++ R)) (.integer E.length) (.integer (lzc E)) (.integer acc)
        (boolT neg) (bin R) (.integer (-(t : Int))) (.integer 6144) =
      .ok (tzExp ((if neg then -(val E : Int) else val E) + t) R) := by
  have lz := lzc_le E
  have cl := coef_length_code (6144 + t)
  have e : ((6144 + t : Nat) : Int) = 6144 + (t : Int) := by omega
  rw [e] at cl
  have lt := dg_lt (6144 + t)
  have ub := val_lt E dE
  generalize (dg (6144 + t)).length = L at cl lt
  by_cases big : L < E.length - lzc E
  · have ge := val_ge E dE (by omega)
    have := pow_mono L (E.length - lzc E - 1) (by omega)
    have nr : ¬ (-6144 ≤ (if neg then -(val E : Int) else val E) + t ∧
        (if neg then -(val E : Int) else val E) + t ≤ 6144) := by
      cases neg <;> simp <;> omega
    have gt : (L : Int) < (E.length : Int) - (lzc E : Int) := by omega
    simp [Elixir.Decimal.«exp_value/8», Erlang.erlang.«abs/1», cl, gt, tzExp, nr]
  · have ngt : ¬ (L : Int) < (E.length : Int) - (lzc E : Int) := by omega
    have dv : Elixir.Decimal.«exp_digits_value/4» (bin (E ++ R)) (.integer E.length) (.integer (lzc E))
        (.integer acc) = .ok (.integer (val E)) := by
      by_cases small : E.length - lzc E ≤ 17
      · have : (E.length : Int) - (lzc E : Int) ≤ 17 := by omega
        simp [Elixir.Decimal.«exp_digits_value/4», this, inv small]
      · have : ¬ (E.length : Int) - (lzc E : Int) ≤ 17 := by omega
        have tk : ((E ++ R).drop (lzc E)).take (E.length - lzc E) = E.drop (lzc E) := by
          rw [List.drop_append_of_le_length lz, List.take_append_of_le_length (by simp)]
          exact List.take_of_length_le (by simp)
        have bp : Erlang.erlang.«binary_part/3» (bin (E ++ R)) (.integer (lzc E))
            (.integer ((E.length : Int) - lzc E)) = .ok (bin (E.drop (lzc E))) := by
          rw [show (E.length : Int) - lzc E = ((E.length - lzc E : Nat) : Int) by omega,
            binary_part_bin _ _ _ (by simp; omega), tk]
        have ne : E.drop (lzc E) ≠ [] := by
          intro c; have := congrArg List.length c; simp at this; omega
        have bi := binary_to_integer_digits (E.drop (lzc E)) ne (fun b hb => dE b (List.mem_of_mem_drop hb))
        rw [val_drop_lzc] at bi
        simp [Elixir.Decimal.«exp_digits_value/4», this, bp, bi]
    have ex : Elixir.Decimal.«exponent/3» (.integer (val E)) (boolT neg) (.integer (-(t : Int))) =
        .ok (.integer ((if neg then -(val E : Int) else val E) + t)) := by
      cases neg <;> simp [Elixir.Decimal.«exponent/3», boolT, Erlang.erlang.«-/1»] <;> omega
    generalize (if neg then -(val E : Int) else val E) + t = v at ex
    by_cases hw : -6144 ≤ v ∧ v ≤ 6144 <;>
      simp [Elixir.Decimal.«exp_value/8», Erlang.erlang.«abs/1», cl, ngt, dv, ex, within_code, tzExp, hw, Term.true,
        Term.false]

theorem parse_exp_neg {exp : Term} {X : List UInt8} {ev : Int} (hX : Expo exp X ev) (R : List UInt8)
    (hR : ∀ b ∈ R.head?, ¬ isDig b ∧ b ≠ 101 ∧ b ≠ 69) (t : Nat) (ht : t ≤ 6144) :
    Elixir.Decimal.«parse_exp/3» (bin (X ++ R)) (.integer (-(t : Int))) (.integer 6144) = .ok (tzExp (ev + t) R) := by
  have nx : tzExp (0 + t) R = .tuple #[.atom "ok", .integer t, bin R] := by
    simp [tzExp]; omega
  cases hX with
  | none =>
    rw [Elixir.Decimal.«parse_exp/3», nx]
    cases R with
    | nil => simp [matchInteger_bin_nil, no_exp_neg _ t ht]
    | cons b r =>
      obtain ⟨-, h1, h2⟩ := hR b (by simp)
      have n1 : ¬ ((b.toNat : Int) = 101) := fun c => h1 (UInt8.toNat_inj.mp (by simp; omega))
      have n2 : ¬ ((b.toNat : Int) = 69) := fun c => h2 (UInt8.toNat_inj.mp (by simp; omega))
      simp [matchInteger_bin_cons, matchTail_bin, n1, n2, no_exp_neg _ t ht]
  | some m sg E hm hs hE dE =>
    obtain ⟨acc, hp, inv⟩ := pdc_start E R dE (fun b hb => (hR b hb).1)
    have ev := exp_value_neg E R acc (decide (sg = [45])) t dE inv
    simp only [List.cons_append, List.append_assoc]
    rw [Elixir.Decimal.«parse_exp/3»]
    have L : E.length ≠ 0 := by simpa using hE
    have dig : ∀ b ∈ E.head?, (b.toNat : Int) ≠ 45 ∧ (b.toNat : Int) ≠ 43 := by
      intro b hb
      have := dE b (List.mem_of_mem_head? hb)
      simp only [isDig] at this
      omega
    rcases hm with rfl | rfl <;> rcases hs with rfl | rfl | rfl
    all_goals simp [matchInteger_bin_cons, matchTail_bin]
    all_goals try (
      obtain ⟨e, es, rfl⟩ : ∃ e es, E = e :: es := List.exists_cons_of_ne_nil hE
      have de := dig e (by simp)
      simp only [matchInteger_bin_cons, List.cons_append, matchTail_bin, Term.Bitstring.extract_some] at hp ⊢
      split
      · rename_i h; simp at h; omega
      split
      · rename_i h; simp at h; omega
      simp only [Lynx.Except.ok_bind])
    all_goals rw [hp]
    all_goals simp only [Lynx.Except.ok_bind]
    all_goals split
    all_goals first
      | (rename_i h; injection h with h; simp at h; first | omega | (simp_all; done))
      | (rename_i h; injection h with h; simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h)
      | (rename_i h; exact (h _ _ _ _ rfl).elim)
    all_goals simpa [boolT] using ev

/-- What `parse/1` returns for the sign `s` and an integer of the digits `P`, ending in a nonzero
digit, followed by `z` zeros, the exponent `ev` and the rest `R`, once the integer has more than 34
significant digits. -/
def tzRes (s : Int) (P : List UInt8) (z : Nat) (ev : Int) (R : List UInt8) : Term :=
  if (((P.length - lzc P + z : Nat) : Int) - 34 ≤ 6144 ∧ ((P.length - lzc P + z : Nat) : Int) - (min z 6144 : Nat) ≤ 34 ∧
      -6144 ≤ ev + (min z 6144 : Nat) ∧ ev + (min z 6144 : Nat) ≤ 6144) then
    .tuple #[dec s (val P * 10 ^ (z - min z 6144)) (ev + (min z 6144 : Nat)), bin R]
  else .atom "error"

theorem lzc_last (Q : List UInt8) (b : UInt8) (hb : b ≠ 48) : lzc (Q ++ [b]) ≤ Q.length := by
  rw [lzc_snoc]
  have := lzc_le Q
  split
  · rename_i h; exact absurd h.2 hb
  · omega

theorem ptz_code (depth : Nat) (Q : List UInt8) (b : UInt8) (hb : b ≠ 48) (db : isDig b)
    (dQ : ∀ x ∈ Q, isDig x) (z : Nat) (T : List UInt8) {exp : Term} {X : List UInt8} {ev : Int}
    (hX : Expo exp X ev) (R : List UInt8) (hR : ∀ x ∈ R.head?, ¬ isDig x ∧ x ≠ 101 ∧ x ≠ 69) :
    Elixir.Decimal.«parse_integer_trailing_zeros/6» (Dispatcher.ofTable Erlang.program.fun_table depth)
        (bin (Q ++ [b] ++ List.replicate z 48 ++ T)) (.integer (Q ++ [b] ++ List.replicate z 48).length)
        (.integer (Q ++ [b] ++ List.replicate z 48).length) (.integer (lzc (Q ++ [b] ++ List.replicate z 48)))
        (bin (X ++ R)) limits =
      .ok (tzRes 1 (Q ++ [b]) z ev R) := by
  have lmax : Term.getMapKeys [.atom "max_digits"] limits = [.integer 34] := by simp [limits, Term.getMapKeys]
  have lexp : Term.getMapKeys [.atom "max_exponent"] limits = [.integer 6144] := by simp [limits, Term.getMapKeys]
  have ll := lzc_last Q b hb
  have lz : lzc (Q ++ [b] ++ List.replicate z 48) = lzc (Q ++ [b]) :=
    lzc_append_of_lt _ _ (by simp; omega)
  have bp := binary_part_bin (Q ++ [b] ++ List.replicate z 48 ++ T) 0 (Q ++ [b] ++ List.replicate z 48).length
    (by simp only [List.length_append]; omega)
  simp only [List.drop_zero, List.take_left', Int.natCast_zero] at bp
  have ctz := ctz_code Q b hb z
  have hlen : (Q ++ [b] ++ List.replicate z 48).length = Q.length + 1 + z := by simp; omega
  have tk : ∀ t, t ≤ z → (Q ++ [b] ++ List.replicate z 48).take (Q.length + 1 + z - t) =
      Q ++ [b] ++ List.replicate (z - t) 48 := by
    intro t ht
    have e : Q ++ [b] ++ List.replicate z 48 = (Q ++ [b] ++ List.replicate (z - t) 48) ++ List.replicate t 48 := by
      rw [List.append_assoc (Q ++ [b]), List.replicate_append_replicate, Nat.sub_add_cancel ht]
    rw [e]
    exact List.take_left' (by simp; omega)
  have bp2 : ∀ t : Nat, t ≤ z → Erlang.erlang.«binary_part/3» (bin (Q ++ [b] ++ List.replicate z 48)) (.integer 0)
      (.integer (((Q ++ [b] ++ List.replicate z 48).length : Int) - (t : Int))) =
      .ok (bin (Q ++ [b] ++ List.replicate (z - t) 48)) := by
    intro t ht
    have := binary_part_bin (Q ++ [b] ++ List.replicate z 48) 0 (Q.length + 1 + z - t) (by simp; omega)
    rw [List.drop_zero, tk t ht] at this
    rw [← this, hlen]
    congr 2
    omega
  have dP : ∀ x ∈ Q ++ [b] ++ List.replicate (z - min z 6144) 48, isDig x := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact dQ x hx
    · exact db
    · rw [List.eq_of_mem_replicate hx]; simp [isDig]
  have bi := binary_to_integer_digits _ (by simp) dP
  rw [val_rep] at bi
  have pe := parse_exp_neg hX R hR (min z 6144) (by omega)
  rw [Elixir.Decimal.«parse_integer_trailing_zeros/6», lz]
  generalize Q ++ [b] ++ List.replicate z 48 = I at *
  have pl : (Q ++ [b]).length = Q.length + 1 := by simp
  simp only [tzRes, pl]
  have tz : min z 6144 ≤ z := by omega
  have t6 : min z 6144 ≤ 6144 := by omega
  generalize min z 6144 = t at *
  simp [bp, lmax, lexp, within_code]
  by_cases h1 : -6144 ≤ (I.length : Int) - (lzc (Q ++ [b]) : Int) - 34 ∧ (I.length : Int) - (lzc (Q ++ [b]) : Int) - 34 ≤ 6144
  · simp only [h1]
    simp [ctz]
    have c1 : ((Q.length + 1 - lzc (Q ++ [b]) : Nat) : Int) + (z : Int) - 34 ≤ 6144 := by omega
    by_cases h2 : (I.length : Int) - (lzc (Q ++ [b]) : Int) - t ≤ 34
    · have c2 : ((Q.length + 1 - lzc (Q ++ [b]) : Nat) : Int) + (z : Int) - t ≤ 34 := by omega
      have n2 : ¬ ((I.length : Int) - (lzc (Q ++ [b]) : Int) - t > 34) := by omega
      by_cases h3 : -6144 ≤ ev + t ∧ ev + t ≤ 6144
      · have bi' := bi
        simp only [List.append_assoc, List.singleton_append] at bi'
        simp [Elixir.Decimal.«exceeds_limit?/2», n2, pe, tzExp, h3, bp2 t tz, bi', c1, c2]
      · simp [Elixir.Decimal.«exceeds_limit?/2», n2, pe, tzExp, h3, Elixir.Decimal.«-parse_integer_trailing_zeros/6-fun-0-/1»]
    · have c2 : ¬ (((Q.length + 1 - lzc (Q ++ [b]) : Nat) : Int) + (z : Int) - t ≤ 34) := by omega
      have n2 : (I.length : Int) - (lzc (Q ++ [b]) : Int) - t > 34 := by omega
      simp [Elixir.Decimal.«exceeds_limit?/2», n2, c2, Elixir.Decimal.«-parse_integer_trailing_zeros/6-fun-0-/1»]
  · have c1 : ¬ (((Q.length + 1 - lzc (Q ++ [b]) : Nat) : Int) + (z : Int) - 34 ≤ 6144) := by omega
    simp [h1, c1, Elixir.Decimal.«-parse_integer_trailing_zeros/6-fun-0-/1»]

theorem parse_unsign_tz (depth : Nat) (Q : List UInt8) (b : UInt8) (hb : b ≠ 48) (db : isDig b)
    (dQ : ∀ x ∈ Q, isDig x) (z : Nat) (dot : Bool) {exp : Term} {X : List UInt8} {ev : Int}
    (hX : Expo exp X ev) (R : List UInt8) (hR : ∀ x ∈ R.head?, ¬ isDig x ∧ x ≠ 46 ∧ x ≠ 101 ∧ x ≠ 69)
    (I : List UInt8) (hI : I = Q ++ [b] ++ List.replicate z 48) (sig : 34 < I.length - lzc I) :
    Elixir.Decimal.«parse_unsign/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
        (bin (I ++ (if dot then [46] else []) ++ (X ++ R))) limits =
      .ok (tzRes 1 (Q ++ [b]) z ev R) := by
  have dI : ∀ x ∈ I, isDig x := by
    intro x hx
    rw [hI] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact dQ x hx
    · exact db
    · rw [List.eq_of_mem_replicate hx]; simp [isDig]
  have pt := ptz_code depth Q b hb db dQ z
  rw [← hI] at pt
  have hxr := expo_head hX R hR
  have lz := lzc_le I
  obtain ⟨c, r, hcr, hc⟩ : ∃ c r, I ++ (if dot then [46] else []) ++ (X ++ R) = c :: r ∧
      (c.toNat : Int) ≠ 105 ∧ (c.toNat : Int) ≠ 73 ∧ (c.toNat : Int) ≠ 110 ∧ (c.toNat : Int) ≠ 78 := by
    cases I with
    | cons c r =>
      have := dI c (by simp)
      simp only [isDig] at this
      exact ⟨c, _, rfl, by omega⟩
    | nil => simp at sig
  rw [Elixir.Decimal.«parse_unsign/2», hcr]
  simp only [matchInteger_bin_cons, Term.Bitstring.extract_some, matchBinary_bin _ 7 (by decide),
    matchBinary_bin _ 2 (by decide), extract_ite]
  have n : ∀ k : Int, (k = 105 ∨ k = 73 ∨ k = 110 ∨ k = 78) → (compare (c.toNat : Int) k = .eq) = False := by
    intro k hk; simp; omega
  simp only [matchTail_bin, Term.isMember_cons, Term.isMember_nil, Term.compareExact_integers, guard_false,
    n 105 (by simp), n 73 (by simp), n 110 (by simp), n 78 (by simp), ↓reduceIte, ite_self]
  rw [← hcr]
  clear n hc hcr c r
  have lmax : Term.getMapKeys [.atom "max_digits"] limits = [.integer 34] := by simp [limits, Term.getMapKeys]
  have I0 : I ≠ [] := by intro e; subst e; simp at sig
  cases dot
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    obtain ⟨acc, hp, -⟩ := pdc_start I (X ++ R) dI (fun x hx => (hxr x hx).1)
    rw [hp]
    simp only [Lynx.Except.ok_bind]
    have pt' := pt (X ++ R) hX R (fun x hx => ⟨(hR x hx).1, (hR x hx).2.2⟩)
    cases hXR : X ++ R with
    | nil =>
      rw [hXR] at pt'
      simp only [List.append_nil] at pt'
      simp (disch := first | omega | simp) [I0, matchInteger_bin_nil, lmax,
        Elixir.Decimal.«exceeds_limit?/2», ite_t, Erlang.erlang.«/=/2», pt']
    | cons x t =>
      have hx := (hxr x (by simp [hXR])).2
      have hx' : (x.toNat : Int) ≠ 46 := fun e => hx (UInt8.toNat_inj.mp (by simp; omega))
      rw [hXR] at pt'
      simp only [matchInteger_bin_cons, Term.Bitstring.extract_some]
      split
      · rename_i h; simp at h; omega
      simp (disch := first | omega | simp) [I0, lmax,
        Elixir.Decimal.«exceeds_limit?/2», ite_t, Erlang.erlang.«/=/2», pt']
  · simp only [↓reduceIte]
    obtain ⟨acc, hp, inv⟩ := pdc_start I (46 :: (X ++ R)) dI (by simp [isDig])
    rw [List.append_assoc, List.singleton_append, hp]
    simp only [Lynx.Except.ok_bind]
    obtain ⟨acc2, hq, -⟩ := pdc_code [] (X ++ R) I acc (by simp) (fun x hx => (hxr x hx).1) inv
    simp only [List.append_nil, List.nil_append] at hq
    have pt' := pt (46 :: (X ++ R)) hX R (fun x hx => ⟨(hR x hx).1, (hR x hx).2.2⟩)
    simp (disch := first | omega | simp) [matchInteger_bin_cons, matchTail_bin, hq, lmax,
      Elixir.Decimal.«exceeds_limit?/2», ite_t, Erlang.erlang.«/=/2», pt', I0]

theorem parse_text_tz (depth : Nat) (S : List UInt8) (hS : S = [] ∨ S = [43] ∨ S = [45]) (Q : List UInt8)
    (b : UInt8) (hb : b ≠ 48) (db : isDig b) (dQ : ∀ x ∈ Q, isDig x) (z : Nat) (dot : Bool) {exp : Term}
    {X : List UInt8} {ev : Int} (hX : Expo exp X ev) (R : List UInt8)
    (hR : ∀ x ∈ R.head?, ¬ isDig x ∧ x ≠ 46 ∧ x ≠ 101 ∧ x ≠ 69)
    (I : List UInt8) (hI : I = Q ++ [b] ++ List.replicate z 48) (sig : 34 < I.length - lzc I) :
    Elixir.Decimal.«parse/1» (Dispatcher.ofTable Erlang.program.fun_table depth)
        (bin (S ++ I ++ (if dot then [46] else []) ++ [] ++ X ++ R)) =
      .ok (tzRes (if S = [45] then -1 else 1) (Q ++ [b]) z ev R) := by
  have hu := parse_unsign_tz depth Q b hb db dQ z dot hX R hR I hI sig
  have dI : ∀ x ∈ I, isDig x := by
    intro x hx
    rw [hI] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact dQ x hx
    · exact db
    · rw [List.eq_of_mem_replicate hx]; simp [isDig]
  have ne : I ++ [] ≠ [] := by intro e; simp at e; subst e; simp at sig
  obtain ⟨c, r, hcr, hc⟩ := body_head I [] (X ++ R) dot dI (by simp) ne
  rw [text_eq S I [] X R dot (by simp), hcr]
  rw [hcr] at hu
  rcases hS with rfl | rfl | rfl
  · rw [parse_plain _ [] (by simp) c r hc, hu]; simp
  · rw [parse_plain _ [43] (by simp) c r hc, hu]; simp
  · simp only [List.singleton_append, ↓reduceIte]
    unfold tzRes at hu ⊢
    split
    · rename_i h
      simp only [h, and_self, ↓reduceIte] at hu
      exact parse_minus_ok _ c r _ _ R hu
    · rename_i h
      simp only [h, ↓reduceIte] at hu
      exact parse_minus_err _ c r hu

theorem min_int (x y : Int) : Erlang.erlang.«min/2» (.integer x) (.integer y) = .ok (.integer (min x y)) := by
  by_cases h : x ≤ y
  · simp [Erlang.erlang.«min/2», Int.isLE_compare, h, Int.min_eq_left h]
  · simp [Erlang.erlang.«min/2», Int.isLE_compare, h, Int.min_eq_right (by omega : y ≤ x)]

open Elixir.Decimal.StringLawsTest in
theorem tz_expected_code (S : List UInt8) (Q : List UInt8)
    (b : UInt8) (hb : b ≠ 48) (db : isDig b) (dQ : ∀ x ∈ Q, isDig x) (z : Nat) {exp : Term}
    {X : List UInt8} {ev : Int} (hX : Expo exp X ev) (R : List UInt8)
    (I : List UInt8) (hI : I = Q ++ [b] ++ List.replicate z 48) :
    «trailing_zeros_expected/4» (bin S) (bin I) exp (bin R) =
      .ok (tzRes (if S = [45] then -1 else 1) (Q ++ [b]) z ev R) := by
  have dI : ∀ x ∈ I, isDig x := by
    intro x hx
    rw [hI] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact dQ x hx
    · exact db
    · rw [List.eq_of_mem_replicate hx]; simp [isDig]
  have v := value_bin I dI 0
  have vI : val I = val (Q ++ [b]) * 10 ^ z := by rw [hI, val_rep]
  rw [vI] at v
  simp only [Int.zero_mul, Int.zero_add] at v
  have tzc := trailing_zeros_code (val (Q ++ [b])) (val_last Q b hb db) z
  have lz : lzc I = lzc (Q ++ [b]) := by
    rw [hI]; exact lzc_append_of_lt _ _ (by have := lzc_last Q b hb; simp; omega)
  have hl : I.length = (Q ++ [b]).length + z := by rw [hI]; simp; omega
  have ll := lzc_last Q b hb
  have pl : (Q ++ [b]).length = Q.length + 1 := by simp
  have mz : min (z : Int) 6144 = ((min z 6144 : Nat) : Int) := by omega
  have tz : min z 6144 ≤ z := by omega
  have dv : Erlang.erlang.«div/2» (.integer ((val (Q ++ [b]) : Int) * 10 ^ z)) (.integer (10 ^ (min z 6144))) =
      .ok (.integer ((val (Q ++ [b]) : Int) * 10 ^ (z - min z 6144))) := by
    have e : 10 ^ z = 10 ^ (z - min z 6144) * 10 ^ (min z 6144) := by rw [← Nat.pow_add, Nat.sub_add_cancel tz]
    have p : 0 < 10 ^ (min z 6144) := Nat.pow_pos (by omega)
    have nd : val (Q ++ [b]) * 10 ^ z / 10 ^ (min z 6144) = val (Q ++ [b]) * 10 ^ (z - min z 6144) := by
      rw [e, ← Nat.mul_assoc, Nat.mul_div_cancel _ p]
    have := Int.natCast_ediv (val (Q ++ [b]) * 10 ^ z) (10 ^ (min z 6144))
    rw [nd] at this
    push_cast at this
    rw [Erlang.erlang.«div/2_nonneg» _ _ (Int.mul_nonneg (by omega) (Int.pow_nonneg (by decide)))
      (Int.ne_of_gt (Int.pow_pos (by decide))), this]
  simp only [«trailing_zeros_expected/4», v, Lynx.Except.ok_bind, tzc, min_int, (expo_code hX).1, significant_bin,
    bin_lit, eq_bins, mz, lz, hl, pl]
  unfold tzRes
  generalize min z 6144 = t at *
  by_cases c : ((((Q ++ [b]).length - lzc (Q ++ [b]) + z : Nat) : Int) - 34 ≤ 6144 ∧
      (((Q ++ [b]).length - lzc (Q ++ [b]) + z : Nat) : Int) - (t : Nat) ≤ 34 ∧ -6144 ≤ ev + (t : Nat) ∧
      ev + (t : Nat) ≤ 6144)
  · have c1 : ((Q.length + 1 + z - lzc (Q ++ [b]) : Nat) : Int) ≤ 6178 := by omega
    have c2 : ((Q.length + 1 + z - lzc (Q ++ [b]) : Nat) : Int) - t ≤ 34 := by omega
    have c3 : (((ev + t).natAbs : Nat) : Int) ≤ 6144 := by omega
    rw [ite_t c]
    by_cases hs : S = [45] <;> simp [hs, c1, c2, c3, Erlang.erlang.«abs/1», test_pow10, dv]
  · rw [ite_f c]
    by_cases d1 : ((Q.length + 1 + z - lzc (Q ++ [b]) : Nat) : Int) ≤ 6178
    · by_cases d2 : ((Q.length + 1 + z - lzc (Q ++ [b]) : Nat) : Int) - t ≤ 34
      · have d3 : ¬ ((((ev + t).natAbs : Nat) : Int) ≤ 6144) := by omega
        simp [d1, d2, d3, Erlang.erlang.«abs/1»]
      · simp [d1, d2, Erlang.erlang.«abs/1»]
    · simp [d1, Erlang.erlang.«abs/1»]

open Elixir.Decimal.StringLawsTest in
theorem parse_integer_trailing_zeros (sign int dot exp rest : Term)
    (requires : «parse_integer_trailing_zeros:requires/5» sign int dot exp rest = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_integer_trailing_zeros:ensures/5» Erlang.program.fun_table depth sign int dot exp rest =
        .ok Term.true := by
  simp only [«parse_integer_trailing_zeros:requires/5», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨hsyn, hsig⟩ := requires
  obtain ⟨S, I, F, R, d, X, ev, rfl, rfl, rfl, hF, rfl, hX, hS, dI, -, -, -, hR⟩ :=
    syntax_spec _ _ _ _ _ _ hsyn
  have F0 : F = [] := by
    have e : bin [] = bin F := hF
    simp [bin] at e
    exact e
  subst F0
  simp [significant_bin] at hsig
  obtain ⟨Q, b, z, hI, hb⟩ := tz_split I (by omega)
  have db : isDig b := dI b (by rw [hI]; simp)
  have dQ : ∀ x ∈ Q, isDig x := fun x hx => dI x (by rw [hI]; simp [hx])
  refine ⟨0, fun depth _ => ?_⟩
  have hp := parse_text_tz depth S hS Q b hb db dQ z d hX R hR I hI (by omega)
  have ht := text_code S I [] R X d exp ev hX
  simp only [Lynx.apply_eq, «parse_integer_trailing_zeros:ensures/5», bin_lit, ht, Lynx.Except.ok_bind, hp,
    tz_expected_code S Q b hb db dQ z hX R I hI]
  exact Erlang.erlang.«==/2_self» _

end DecimalLaws
