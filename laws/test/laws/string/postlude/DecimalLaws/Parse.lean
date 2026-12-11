module

public import DecimalLaws.ToString

@[expose] public section

/-!
`parse_unsign/2` reads an integer digit run, an optional point and fraction digit run, and an
optional exponent, with the limits of `parse/1`. The coefficient has at most 34 significant
digits here, so the over-limit path through `parse_integer_trailing_zeros/6` is never taken.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem matchBinary_bin' (l : List UInt8) (k : Nat) :
    Term.Bitstring.matchBinary (bin l) (.integer k) 8 =
      if k ≤ l.length then some (bin (l.take k), bin (l.drop k)) else none := by
  simp only [Term.Bitstring.matchBinary, bin, Term.Bitstring.bitSize, ByteArray.size, List.size_toArray]
  by_cases h : k ≤ l.length
  · simp [h]
    split <;> (try simp_all) <;> omega
  · simp [h]
    split <;> (try simp_all) <;> omega

theorem matchBinary_bin (l : List UInt8) (k : Int) (hk : 0 ≤ k) :
    Term.Bitstring.matchBinary (bin l) (.integer k) 8 =
      if k.toNat ≤ l.length then some (bin (l.take k.toNat), bin (l.drop k.toNat)) else none := by
  have := matchBinary_bin' l k.toNat
  rwa [Int.toNat_of_nonneg hk] at this

theorem pdc_start (ds rest : List UInt8) (hds : ∀ b ∈ ds, isDig b) (hrest : ∀ b ∈ rest.head?, ¬ isDig b) :
    ∃ acc, Elixir.Decimal.«parse_digits_count/4» (bin (ds ++ rest)) (.integer 0) (.integer 0) (.integer 0) =
      .ok (.tuple #[.integer ds.length, .integer (lzc ds), .integer acc, bin rest]) ∧ Inv ds acc := by
  obtain ⟨acc, h, inv⟩ := pdc_code ds rest [] 0 hds hrest (by simp [Inv, lzc, val])
  exact ⟨acc, by simpa [lzc] using h, by simpa using inv⟩

theorem parse_exp_none (fs : Nat) (h : fs ≤ 6144) :
    Elixir.Decimal.«parse_exp/3» (bin []) (.integer fs) (.integer 6144) =
      .ok (.tuple #[.atom "ok", .integer (-(fs : Int)), bin []]) := by
  rw [Elixir.Decimal.«parse_exp/3»]
  simp (disch := omega) [matchInteger_bin_nil, Elixir.Decimal.«no_exp/3», Elixir.Decimal.«within_exponent_limit?/2»,
    Erlang.erlang.«abs/1», ite_t]
  rfl

theorem parse_exp_some (neg : Bool) (ex : List UInt8) (fs : Nat) (hfs : fs ≤ 33) (ne : ex ≠ [])
    (dig : ∀ b ∈ ex, isDig b) (len : ex.length ≤ 4)
    (lim : -6144 ≤ (if neg then -(val ex : Int) else val ex) - fs ∧
      (if neg then -(val ex : Int) else val ex) - fs ≤ 6144) :
    Elixir.Decimal.«parse_exp/3» (bin (69 :: (if neg then 45 else 43) :: ex)) (.integer fs) (.integer 6144) =
      .ok (.tuple #[.atom "ok", .integer ((if neg then -(val ex : Int) else val ex) - fs), bin []]) := by
  obtain ⟨acc, hp, inv⟩ := pdc_start ex [] dig (by simp)
  simp only [List.append_nil] at hp
  have accv : acc = val ex := inv (by have := lzc_le ex; omega)
  have L1 : 1 ≤ ex.length := by cases ex <;> simp_all
  have c4 : (dg (6144 + fs)).length = 4 := digits_unique _ 4 (by omega) (by omega) (by omega) (by omega)
  have cl := coef_length_code (6144 + fs)
  have e : ((6144 + fs : Nat) : Int) = 6144 + (fs : Int) := by omega
  rw [c4, e] at cl
  have lz := lzc_le ex
  rw [Elixir.Decimal.«parse_exp/3»]
  subst accv
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at lim ⊢ <;>
    simp [matchInteger_bin_cons, matchTail_bin, hp] <;> split
  all_goals first
    | (rename_i h; injection h with h; simp at h; simp_all; done)
    | (rename_i h; injection h with h; simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h)
    | (rename_i h; exact (h _ _ _ _ rfl).elim)
  all_goals
    try simp (disch := omega) [Elixir.Decimal.«exp_value/8», cl, ite_t, ite_f, Elixir.Decimal.«exp_digits_value/4»,
      Elixir.Decimal.«exponent/3», Elixir.Decimal.«within_exponent_limit?/2», Erlang.erlang.«abs/1»]
  all_goals rfl

theorem parse_exp_plain (ex : List UInt8) (ne : ex ≠ []) (dig : ∀ b ∈ ex, isDig b) (len : ex.length ≤ 4)
    (lim : val ex ≤ 6144) :
    Elixir.Decimal.«parse_exp/3» (bin (69 :: ex)) (.integer 0) (.integer 6144) =
      .ok (.tuple #[.atom "ok", .integer (val ex), bin []]) := by
  obtain ⟨b, r, rfl⟩ : ∃ b r, ex = b :: r := by
    cases ex with
    | nil => exact absurd rfl ne
    | cons b r => exact ⟨b, r, rfl⟩
  have hb := dig b (by simp)
  simp only [isDig] at hb
  obtain ⟨acc, hp, inv⟩ := pdc_start (b :: r) [] dig (by simp)
  simp only [List.append_nil] at hp
  have lz := lzc_le (b :: r)
  have accv : acc = val (b :: r) := inv (by omega)
  have c4 : (dg 6144).length = 4 := digits_unique _ 4 (by omega) (by omega) (by omega) (by omega)
  have cl : Elixir.Decimal.«coef_length/1» (.integer 6144) = .ok (.integer 4) := by
    have := coef_length_code 6144
    rw [c4] at this
    exact this
  rw [Elixir.Decimal.«parse_exp/3»]
  subst accv
  simp only [matchInteger_bin_cons, matchTail_bin, Term.Bitstring.extract_some]
  simp
  split
  · rename_i h; simp at h; omega
  split
  · rename_i h; simp at h; omega
  simp [hp]
  split
  · rename_i h; injection h with h; simp at h; omega
  · rename_i h; injection h with h; simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [List.length_cons] at len lz
    simp (disch := omega) [Elixir.Decimal.«exp_value/8», cl, ite_t, ite_f, Elixir.Decimal.«exp_digits_value/4»,
      Elixir.Decimal.«exponent/3», Elixir.Decimal.«within_exponent_limit?/2», Erlang.erlang.«abs/1»]
    rfl
  · rename_i h; exact (h _ _ _ _ rfl).elim

theorem extract_ite {α : Type} (c : Prop) [Decidable c] (x y : Term) (f : Term → Term → α) (g : Unit → α) :
    Term.Bitstring.extract (if c then some (x, y) else none) f g = if c then f x y else g () := by
  split <;> simp

theorem parse_coef_code (ds1 ds2 tail : List UInt8) (dot : Bool) (acc : Int)
    (h1 : ds1 ≠ []) (d1 : ∀ b ∈ ds1, isDig b) (d2 : ∀ b ∈ ds2, isDig b) (hdot : dot = false → ds2 = [])
    (inv : Inv (ds1 ++ ds2) acc) :
    Elixir.Decimal.«parse_coef/5» (bin (ds1 ++ (if dot then 46 :: ds2 else []) ++ tail)) (.integer ds1.length)
        (.integer ds2.length) (.integer ((ds1 ++ ds2).length - lzc (ds1 ++ ds2) : Nat)) (.integer acc) =
      .ok (.integer (val (ds1 ++ ds2))) := by
  have L1 : 1 ≤ ds1.length := by cases ds1 <;> simp_all
  have lz := lzc_le (ds1 ++ ds2)
  have v1 := binary_to_integer_digits ds1 h1 d1
  have p1 : ∀ t : List UInt8, Erlang.erlang.«binary_part/3» (bin (ds1 ++ t)) (.integer 0) (.integer ds1.length) =
      .ok (bin ds1) := by
    intro t
    have := binary_part_bin (ds1 ++ t) 0 ds1.length (by simp)
    simpa using this
  rw [Elixir.Decimal.«parse_coef/5».eq_def]
  by_cases small : (ds1 ++ ds2).length - lzc (ds1 ++ ds2) ≤ 17
  · have : (((ds1 ++ ds2).length - lzc (ds1 ++ ds2) : Nat) : Int) ≤ 17 := by omega
    generalize ((ds1 ++ ds2).length - lzc (ds1 ++ ds2) : Nat) = G at this
    simp [this, inv small]
  have : ¬ (((ds1 ++ ds2).length - lzc (ds1 ++ ds2) : Nat) : Int) ≤ 17 := by omega
  generalize hG : ((ds1 ++ ds2).length - lzc (ds1 ++ ds2) : Nat) = G at this
  simp only [Erlang.erlang.«=</2_integers», this, ↓reduceIte, Term.false, guard_false]
  by_cases e2 : ds2 = []
  · subst e2
    cases dot <;> simp [p1, v1]
  · have dt : dot = true := by cases dot <;> simp_all
    subst dt
    have v2 := binary_to_integer_digits ds2 e2 d2
    have p2 : Erlang.erlang.«binary_part/3» (bin (ds1 ++ 46 :: (ds2 ++ tail))) (.integer (ds1.length + 1))
        (.integer ds2.length) = .ok (bin ds2) := by
      have := binary_part_bin (ds1 ++ 46 :: (ds2 ++ tail)) (ds1.length + 1) ds2.length (by simp; omega)
      simpa [List.drop_append_of_le_length] using this
    split
    · rename_i h; simp at h; exact absurd h e2
    · by_cases hc : G ≤ ds2.length
      · simp only [List.length_append] at hG lz
        have hl : lzc (ds1 ++ ds2) = ds1.length + (ds2.length - G) := by omega
        have dr : (ds1 ++ ds2).drop (lzc (ds1 ++ ds2)) = ds2.drop (ds2.length - G) := by
          have z : List.drop (ds1.length + (ds2.length - G)) ds1 = [] := List.drop_eq_nil_of_le (by omega)
          have i : ds1.length + (ds2.length - G) - ds1.length = ds2.length - G := by omega
          rw [hl, List.drop_append, z, i, List.nil_append]
        have vd : val (ds2.drop (ds2.length - G)) = val (ds1 ++ ds2) := by
          rw [← dr]
          exact val_drop_lzc _
        have ne : ds2.drop (ds2.length - G) ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this
          omega
        have dd : ∀ b ∈ ds2.drop (ds2.length - G), isDig b := fun b hb => d2 b (List.mem_of_mem_drop hb)
        have v3 := binary_to_integer_digits _ ne dd
        have p3 : Erlang.erlang.«binary_part/3» (bin (ds1 ++ 46 :: (ds2 ++ tail)))
            (.integer ((ds1.length : Int) + 1 + ds2.length - G)) (.integer G) =
            .ok (bin (ds2.drop (ds2.length - G))) := by
          have := binary_part_bin (ds1 ++ 46 :: (ds2 ++ tail)) (ds1.length + 1 + (ds2.length - G)) G
            (by simp; omega)
          have e : ((ds1.length + 1 + (ds2.length - G) : Nat) : Int) = (ds1.length : Int) + 1 + ds2.length - G := by
            omega
          rw [e] at this
          rw [this]
          congr 2
          have d : (ds1 ++ 46 :: (ds2 ++ tail)).drop (ds1.length + 1 + (ds2.length - G)) =
              ds2.drop (ds2.length - G) ++ tail := by
            have hk : ds2.length - G ≤ ds2.length := by omega
            have z : List.drop (ds1.length + 1 + (ds2.length - G)) ds1 = [] := List.drop_eq_nil_of_le (by omega)
            have i : ds1.length + 1 + (ds2.length - G) - ds1.length = ds2.length - G + 1 := by omega
            rw [List.drop_append, z, i, List.nil_append, List.drop_succ_cons, List.drop_append_of_le_length hk]
          rw [d, List.take_append_of_le_length (by simp; omega)]
          exact List.take_of_length_le (by simp; omega)
        simp [hc, p3, v3, vd]
      · simp [hc, p1, v1, p2, v2, pow10_nat, val_append]

theorem pc_nodot (ds1 tail : List UInt8) (acc i f g : Int) (h1 : ds1 ≠ []) (d1 : ∀ b ∈ ds1, isDig b)
    (inv : Inv ds1 acc) (hi : i = ds1.length) (hf : f = 0) (hg : g = ds1.length - lzc ds1) :
    Elixir.Decimal.«parse_coef/5» (bin (ds1 ++ tail)) (.integer i) (.integer f) (.integer g) (.integer acc) =
      .ok (.integer (val ds1)) := by
  have := parse_coef_code ds1 [] tail false acc h1 d1 (by simp) (by simp) (by simpa using inv)
  have lz := lzc_le ds1
  simp only [List.append_nil, Bool.false_eq_true, ↓reduceIte, List.length_nil] at this
  subst hi hf hg
  rw [← this]
  congr 2
  omega

theorem pc_dot (ds1 ds2 tail : List UInt8) (acc i f g : Int) (h1 : ds1 ≠ []) (d1 : ∀ b ∈ ds1, isDig b)
    (d2 : ∀ b ∈ ds2, isDig b) (inv : Inv (ds1 ++ ds2) acc) (hi : i = ds1.length)
    (hf : f = ds2.length) (hg : g = (ds1 ++ ds2).length - lzc (ds1 ++ ds2)) :
    Elixir.Decimal.«parse_coef/5» (bin (ds1 ++ 46 :: (ds2 ++ tail))) (.integer i) (.integer f) (.integer g)
        (.integer acc) = .ok (.integer (val (ds1 ++ ds2))) := by
  have := parse_coef_code ds1 ds2 tail true acc h1 d1 d2 (by simp) inv
  have lz := lzc_le (ds1 ++ ds2)
  simp only [↓reduceIte] at this
  subst hi hf hg
  rw [← this]
  congr 2
  all_goals first | (simp; done) | omega

/-- The limits `parse/1` passes. -/
def limits : Term := .map [(.atom "max_digits", .integer 34), (.atom "max_exponent", .integer 6144)]

theorem parse_unsign_code (d : Dispatcher) (ds1 ds2 tail : List UInt8) (dot : Bool) (X : Int)
    (h1 : ds1 ≠ []) (d1 : ∀ b ∈ ds1, isDig b) (d2 : ∀ b ∈ ds2, isDig b) (hdot : dot = false → ds2 = [])
    (sig : (ds1 ++ ds2).length - lzc (ds1 ++ ds2) ≤ 34)
    (htail : tail = [] ∨ ∃ r, tail = 69 :: r)
    (hexp : Elixir.Decimal.«parse_exp/3» (bin tail) (.integer ds2.length) (.integer 6144) =
      .ok (.tuple #[.atom "ok", .integer X, bin []])) (V : Nat) (hV : V = val (ds1 ++ ds2)) :
    Elixir.Decimal.«parse_unsign/2» d (bin (ds1 ++ (if dot then 46 :: ds2 else []) ++ tail)) limits =
      .ok (.tuple #[dec 1 V X, bin []]) := by
  obtain ⟨b, r, rfl⟩ : ∃ b r, ds1 = b :: r := by
    cases ds1 with
    | nil => exact absurd rfl h1
    | cons b r => exact ⟨b, r, rfl⟩
  have hb := d1 b (by simp)
  simp only [isDig] at hb
  rw [Elixir.Decimal.«parse_unsign/2»]
  simp only [List.cons_append, matchInteger_bin_cons, Term.Bitstring.extract_some, matchBinary_bin _ 7 (by decide),
    matchBinary_bin _ 2 (by decide), extract_ite]
  have n : ∀ k : Int, (k = 105 ∨ k = 73 ∨ k = 110 ∨ k = 78) → (compare (b.toNat : Int) k = .eq) = False := by
    intro k hk; simp; omega
  simp only [matchTail_bin, Term.isMember_cons, Term.isMember_nil, Term.compareExact_integers, guard_false,
    n 105 (by simp), n 73 (by simp), n 110 (by simp), n 78 (by simp), ↓reduceIte, ite_self]
  rw [show b :: ((r ++ if dot = true then 46 :: ds2 else []) ++ tail) =
    (b :: r) ++ ((if dot = true then 46 :: ds2 else []) ++ tail) by simp]
  generalize hD : b :: r = ds1 at *
  have L1 : 1 ≤ ds1.length := by rw [← hD]; simp
  have h1 : ds1 ≠ [] := by rw [← hD]; simp
  clear n hb hD
  subst hV
  have lmax : Term.getMapKeys [.atom "max_digits"] limits = [.integer 34] := by simp [limits, Term.getMapKeys]
  have lexp : Term.getMapKeys [.atom "max_exponent"] limits = [.integer 6144] := by simp [limits, Term.getMapKeys]
  have lz := lzc_le (ds1 ++ ds2)
  cases dot
  · have e2 := hdot rfl
    subst e2
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    obtain ⟨acc, hp, inv⟩ := pdc_start ds1 tail d1 (by rcases htail with rfl | ⟨r, rfl⟩ <;> simp [isDig])
    rw [hp]
    simp only [Lynx.Except.ok_bind]
    have hexp' : ∀ f : Int, f = 0 → Elixir.Decimal.«parse_exp/3» (bin tail) (.integer f) (.integer 6144) =
        .ok (.tuple #[.atom "ok", .integer X, bin []]) := by
      intro f hf; subst hf; simpa using hexp
    have sig' : ds1.length - lzc ds1 ≤ 34 := by simpa using sig
    rcases htail with rfl | ⟨r, rfl⟩
    · have pc := pc_nodot ds1 [] acc
      simp only [List.append_nil] at pc
      simp (disch := first | omega | simp) [h1, matchInteger_bin_nil, lmax, lexp, dec,
        Elixir.Decimal.«exceeds_limit?/2», ite_f, Erlang.erlang.«/=/2», hexp', pc _ _ _ h1 d1 inv]
    · simp (disch := first | omega | simp) [h1, matchInteger_bin_cons, lmax, lexp, dec,
        Elixir.Decimal.«exceeds_limit?/2», ite_f, Erlang.erlang.«/=/2», hexp', pc_nodot ds1 _ acc _ _ _ h1 d1 inv]
      done
  · simp only [↓reduceIte, List.cons_append]
    obtain ⟨acc, hp, inv⟩ := pdc_start ds1 (46 :: (ds2 ++ tail)) d1 (by simp [isDig])
    rw [hp]
    simp only [Lynx.Except.ok_bind]
    obtain ⟨acc2, hq, inv2⟩ := pdc_code ds2 tail ds1 acc d2
      (by rcases htail with rfl | ⟨r, rfl⟩ <;> simp [isDig]) inv
    have hexp' : ∀ f : Int, f = ds2.length → Elixir.Decimal.«parse_exp/3» (bin tail) (.integer f) (.integer 6144) =
        .ok (.tuple #[.atom "ok", .integer X, bin []]) := by
      intro f hf; subst hf; exact hexp
    simp only [List.length_append] at sig lz hq
    simp (disch := first | omega | simp) [matchInteger_bin_cons, matchTail_bin, hq, lmax, lexp, dec,
      Elixir.Decimal.«exceeds_limit?/2», ite_f, Erlang.erlang.«/=/2», hexp',
      pc_dot ds1 ds2 tail acc2 _ _ _ h1 d1 d2 inv2]
    done

end DecimalLaws
