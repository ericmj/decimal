module

public import DecimalLaws.Align
public import DecimalLaws.Pure
public import Elixir.Decimal

@[expose] public section

open Lynx

/-!
`sum_sign/1`, which `compare/3` uses when the exponents of its arguments are
far apart, on at most three terms with signs `1` or `-1`. `sum_terms/2` drops
the zero terms and keys the others by adjusted exponent (`sum_terms_code`),
`List.keysort/2` returns a permutation of them sorted by key
(`list_keysort_code`, by evaluation on at most three terms), and `sum_sign/3`
adds them from the largest adjusted exponent down. Once the next term's
adjusted exponent is below `exp - 1`, each remaining term is below
`10 ^ (exp - 1)` and fewer than ten of them can't reach the partial sum, a
nonzero multiple of `10 ^ exp`, so its sign is final (`sum_sign3`). Values are
aligned at an exponent `B` at most every term's.
-/

namespace DecimalLaws

open Elixir.Decimal

/-- A keyed term `{adjusted_exp, signed_coef, exp}` as `sum_terms/2` builds it. -/
abbrev kterm (t : Int × Int × Int) : Term := .tuple #[.integer t.1, .integer t.2.1, .integer t.2.2]

/-- The value of a keyed term aligned at the exponent `B`. -/
def kval (B : Int) (t : Int × Int × Int) : Int := t.2.1 * 10 ^ (t.2.2 - B).toNat

/-- A keyed term of a nonzero coefficient at an exponent at least `B`, keyed by
its adjusted exponent. -/
def KGood (B : Int) (t : Int × Int × Int) : Prop :=
  t.2.1 ≠ 0 ∧ B ≤ t.2.2 ∧ ∃ L : Nat, DigitsOf t.2.1.natAbs L ∧ t.1 = t.2.2 + L - 1

theorem integer_sign_code (i : Int) : «integer_sign/1» (.integer i) = .ok (.integer i.sign) := by
  simp only [«integer_sign/1», gt_int, lt_int, guard_tb]
  rcases Int.lt_trichotomy i 0 with h | h | h
  · simp [h, Int.sign_eq_neg_one_of_neg h, show ¬ 0 < i by omega]
  · subst h; simp
  · simp [h, Int.sign_eq_one_of_pos h]

/-- A keyed term with adjusted exponent at most `k - 2` is below `10 ^ (k - 1)`
once aligned at `B`. -/
theorem kval_bound_nat (B k : Int) (t : Int × Int × Int) (g : KGood B t) (h : t.1 ≤ k - 2) :
    (kval B t).natAbs + 1 ≤ 10 ^ (k - 1 - B).toNat := by
  obtain ⟨-, hB, L, ⟨-, hL⟩, ha⟩ := g
  unfold kval
  rw [Int.natAbs_mul, Int.natAbs_pow]
  simp only [Int.reduceAbs]
  have : t.2.1.natAbs * 10 ^ (t.2.2 - B).toNat < 10 ^ (k - 1 - B).toNat :=
    calc t.2.1.natAbs * 10 ^ (t.2.2 - B).toNat
        < 10 ^ L * 10 ^ (t.2.2 - B).toNat := Nat.mul_lt_mul_of_pos_right hL (Nat.pow_pos (by decide))
      _ = 10 ^ (L + (t.2.2 - B).toNat) := (Nat.pow_add _ _ _).symm
      _ ≤ 10 ^ (k - 1 - B).toNat := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem kval_bound (B k : Int) (t : Int × Int × Int) (g : KGood B t) (h : t.1 ≤ k - 2) :
    -((10 : Int) ^ (k - 1 - B).toNat - 1) ≤ kval B t ∧ kval B t ≤ (10 : Int) ^ (k - 1 - B).toNat - 1 := by
  have hn := kval_bound_nat B k t g h
  have : ((kval B t).natAbs : Int) + 1 ≤ ((10 ^ (k - 1 - B).toNat : Nat) : Int) := by exact_mod_cast hn
  push_cast at this
  omega

theorem sum_bound (f : α → Int) (K : Int) (l : List α) (h : ∀ t ∈ l, -K ≤ f t ∧ f t ≤ K) :
    -(l.length * K) ≤ (l.map f).sum ∧ (l.map f).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons t rest ih =>
    have ht := h t (List.mem_cons_self ..)
    have hr := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul]
    omega

/-- A sum smaller in magnitude than `P` leaves the sign of `P`. -/
theorem sign_add_small (P S M : Int) (hM : M ≤ P.natAbs) (hS : -M < S ∧ S < M) :
    (P + S).sign = P.sign := by
  rcases Int.lt_trichotomy P 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by omega)]
  · omega
  · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos (by omega)]

theorem big_mul (i M : Int) (hi : i ≠ 0) (hM : 0 ≤ M) : M ≤ ((i * M).natAbs : Int) := by
  rcases (by omega : 1 ≤ i ∨ i ≤ -1) with h | h
  · have := Int.mul_le_mul_of_nonneg_right h hM
    rw [Int.one_mul] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_right h hM
    rw [Int.neg_mul, Int.one_mul] at this
    omega

theorem pow_split (a b c : Int) (hab : b ≤ a) (hbc : c ≤ b) :
    (10 : Int) ^ (a - c).toNat = 10 ^ (a - b).toNat * 10 ^ (b - c).toNat := by
  rw [← Int.pow_add]; congr 1; omega

/-- `sum_sign/3` returns the sign of the partial sum `P` plus the remaining
terms, when they are sorted by descending adjusted exponent and fewer than ten. -/
theorem sum_sign3 (B : Int) (l : List (Int × Int × Int)) :
    ∀ (int P : Int) (x : Term), l.Pairwise (fun s t => t.1 ≤ s.1) → (∀ t ∈ l, KGood B t) →
      l.length ≤ 9 →
      ((int = 0 ∧ P = 0) ∨
        (int ≠ 0 ∧ ∃ xe : Int, x = .integer xe ∧ B ≤ xe ∧ P = int * 10 ^ (xe - B).toNat)) →
      «sum_sign/3» (Term.list (l.map kterm)) (.integer int) x =
        .ok (.integer (P + (l.map (kval B)).sum).sign) := by
  induction l with
  | nil =>
    intro int P x _ _ _ hP
    rw [«sum_sign/3».eq_def]
    simp only [List.map_nil, List.sum_nil, Int.add_zero, integer_sign_code]
    rcases hP with ⟨rfl, rfl⟩ | ⟨-, xe, -, -, rfl⟩
    · rfl
    · rw [Int.sign_mul, Int.sign_eq_one_of_pos (Int.pow_pos (by decide)), Int.mul_one]
  | cons t rest ih =>
    intro int P x hs hg hl hP
    obtain ⟨a, v, e⟩ := t
    have hs' := List.pairwise_cons.mp hs
    have gt : KGood B (a, v, e) := hg _ (List.mem_cons_self ..)
    have gr : ∀ s ∈ rest, KGood B s := fun s h => hg s (List.mem_cons_of_mem _ h)
    have lr : rest.length ≤ 9 := by simp at hl; omega
    obtain ⟨v0, eB, L, hd, ha⟩ := gt
    simp only at v0 eB hd ha
    rcases hP with ⟨rfl, rfl⟩ | ⟨i0, xe, rfl, hxe, rfl⟩
    · rw [«sum_sign/3».eq_def]
      simp only [List.map_cons]
      rw [ih v (kval B (a, v, e)) (.integer e) hs'.2 gr lr (.inr ⟨v0, e, rfl, eB, rfl⟩)]
      simp
    · rw [«sum_sign/3».eq_def]
      simp only [List.map_cons]
      split
      · rename_i heq; simp at heq
      · rename_i heq; simp at heq; omega
      · rename_i hcons _
        simp only [Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at hcons
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hcons
        have L1 : 1 ≤ L := by
          rcases L with _ | L
          · have := hd.2; simp only [Nat.pow_zero] at this; omega
          · omega
        simp only [sub_int, Lynx.Except.ok_bind, lt_int]
        by_cases hlt : a < xe - 1
        · simp only [tb_of_pos hlt, integer_sign_code, List.sum_cons]
          have hall : ∀ s ∈ (a, v, e) :: rest, s.1 ≤ xe - 2 := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs
            · simp; omega
            · have := hs'.1 s hs; simp at this; omega
          have hb := sum_bound (kval B) ((10 : Int) ^ (xe - 1 - B).toNat - 1) ((a, v, e) :: rest) (by
            intro s hs
            exact kval_bound B xe s (hg s hs) (hall s hs))
          simp only [List.map_cons, List.sum_cons] at hb
          have hM : (10 : Int) ^ (xe - B).toNat = 10 * 10 ^ (xe - 1 - B).toNat := by
            rw [show (xe - B).toNat = (xe - 1 - B).toNat + 1 by omega, Int.pow_succ, Int.mul_comm]
          have hK0 : (0 : Int) < 10 ^ (xe - 1 - B).toNat := Int.pow_pos (by decide)
          generalize kval B (a, v, e) + (List.map (kval B) rest).sum = S at hb ⊢
          generalize (10 : Int) ^ (xe - 1 - B).toNat = K at hb hM hK0
          have h9 : (((a, v, e) :: rest).length : Int) * (K - 1) ≤ 9 * (K - 1) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          rw [hM, sign_add_small (int * (10 * K)) S (10 * K) (big_mul _ _ i0 (by omega)) (by omega),
            Int.sign_mul, Int.sign_eq_one_of_pos (a := 10 * K) (by omega), Int.mul_one]
        · simp only [tb_of_neg hlt, min_int, sub_int, Lynx.Except.ok_bind]
          rw [pow10_int _ (by omega), pow10_int _ (by omega)]
          simp only [Lynx.Except.ok_bind, mul_int, add_int]
          have hm : B ≤ min xe e := by omega
          rw [ih _ ((int * 10 ^ (xe - min xe e).toNat + v * 10 ^ (e - min xe e).toNat) *
            10 ^ (min xe e - B).toNat) _ hs'.2 gr lr ?_]
          · rw [pow_split xe (min xe e) B (by omega) hm]
            simp only [kval, List.sum_cons]
            rw [pow_split e (min xe e) B (by omega) hm]
            simp only [Int.add_mul, Int.mul_assoc, Int.add_assoc]
          · by_cases z : int * 10 ^ (xe - min xe e).toNat + v * 10 ^ (e - min xe e).toNat = 0
            · exact .inl ⟨z, by rw [z, Int.zero_mul]⟩
            · exact .inr ⟨z, _, rfl, hm, rfl⟩
      · rename_i _ h3 _
        exact (h3 _ _ _ _ rfl).elim

theorem elem1_kterm (t : Int × Int × Int) :
    Erlang.erlang.«element/2» (.integer 1) (kterm t) = .ok (.integer t.1) := by
  simp [Erlang.erlang.«element/2»]

theorem ks_guard {α : Type} (body next : Unit → Except Exception α) :
    Lynx.Except.guard (do
        let _3 ← Erlang.erlang.«>/2» (Term.integer 1) (Term.integer 0)
        Erlang.erlang.«and/2» (Term.atom "true") _3) body next = body () := by
  simp [Erlang.erlang.«and/2»]

/-- What `:lists.keysort/2` returns on a list of at most three keyed terms: a
permutation of it sorted by sumKey. -/
theorem keysort_code (l : List (Int × Int × Int)) (hl : l.length ≤ 3) :
    ∃ l' : List (Int × Int × Int),
      Erlang.lists.«keysort/2» (.integer 1) (Term.list (l.map kterm)) = .ok (Term.list (l'.map kterm)) ∧
        l'.Perm l ∧ l'.Pairwise (fun s t => s.1 ≤ t.1) := by
  match l, hl with
  | [], _ => exact ⟨[], by simp [Erlang.lists.«keysort/2»]; rfl, .nil, .nil⟩
  | [x], _ => exact ⟨[x], by simp [Erlang.lists.«keysort/2»]; rfl, .refl _, by simp⟩
  | [x, y], _ =>
    simp only [Erlang.lists.«keysort/2», List.map_cons, List.map_nil, ks_guard, elem1_kterm, Lynx.Except.ok_bind,
      le_int, guard_tb]
    by_cases h : x.1 ≤ y.1
    · exact ⟨[x, y], by simp [h], .refl _, by simp [h]⟩
    · exact ⟨[y, x], by simp [h], .swap .., by simp; omega⟩
  | [x, y, z], _ =>
    simp only [Erlang.lists.«keysort/2», List.map_cons, List.map_nil, ks_guard, elem1_kterm, Lynx.Except.ok_bind,
      le_int, guard_tb]
    by_cases a : x.1 ≤ y.1 <;> by_cases b : y.1 ≤ z.1 <;> by_cases c : x.1 ≤ z.1 <;>
      simp only [a, b, c, ↓reduceIte]
    · exact ⟨[x, y, z], rfl, .refl _, by simp; omega⟩
    · exact ⟨[x, y, z], rfl, .refl _, by simp; omega⟩
    · exact ⟨[x, z, y], rfl, .cons _ (.swap ..), by simp; omega⟩
    · exact ⟨[z, x, y], rfl, (List.perm_middle (l₁ := [x, y]) (l₂ := [])).symm, by simp; omega⟩
    · exact ⟨[y, x, z], rfl, .swap .., by simp; omega⟩
    · exact ⟨[y, z, x], rfl, List.perm_middle (l₁ := [y, z]) (l₂ := []), by simp; omega⟩
    · exact ⟨[y, x, z], rfl, .swap .., by simp; omega⟩
    · exact ⟨[z, y, x], rfl, (List.perm_middle (l₁ := [y, x]) (l₂ := [])).symm.trans (.swap ..),
        by simp; omega⟩

theorem list_keysort_code (D : Dispatcher) (l : List (Int × Int × Int)) (hl : l.length ≤ 3) :
    ∃ l' : List (Int × Int × Int),
      Elixir.List.«keysort/2» D (Term.list (l.map kterm)) (.integer 0) = .ok (Term.list (l'.map kterm)) ∧
        l'.Perm l ∧ l'.Pairwise (fun s t => s.1 ≤ t.1) := by
  obtain ⟨l', h, p, s⟩ := keysort_code l hl
  refine ⟨l', ?_, p, s⟩
  have il : Erlang.erlang.«is_list/1» (Term.list (l.map kterm)) = .ok Term.true := by
    cases l <;> simp [Erlang.erlang.«is_list/1»]
  simp only [Elixir.List.«keysort/2», Elixir.List.«keysort/3», il, Erlang.erlang.«is_integer/1»,
    Term.«true», Lynx.Except.andAlso, add_int]
  simpa using h

theorem reverse_code (xs : List Term) (h : xs.length ≤ 3) :
    Erlang.lists.«reverse/1» (Term.list xs) = .ok (Term.list xs.reverse) := by
  match xs, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl

theorem perm_sum_map (f : α → Int) {l₁ l₂ : List α} (p : l₁.Perm l₂) :
    (l₁.map f).sum = (l₂.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- An input term `{sign, coef, exp}` of `sum_sign/1`. -/
abbrev itup (t : Int × Nat × Int) : Term := .tuple #[.integer t.1, .integer t.2.1, .integer t.2.2]

/-- The keyed term `sum_terms/2` builds from a nonzero input term. -/
def sumKey (t : Int × Nat × Int) : Int × Int × Int := (t.2.2 + ndig t.2.1 - 1, t.1 * t.2.1, t.2.2)

theorem sum_terms_code (inp : List (Int × Nat × Int)) :
    ∀ acc : List (Int × Int × Int),
      «sum_terms/2» (Term.list (inp.map itup)) (Term.list (acc.map kterm)) =
        .ok (Term.list ((((inp.filter (fun t => t.2.1 != 0)).map sumKey).reverse ++ acc).map kterm)) := by
  induction inp with
  | nil => intro acc; rw [«sum_terms/2».eq_def]; simp
  | cons t rest ih =>
    intro acc
    obtain ⟨s, c, e⟩ := t
    rw [«sum_terms/2».eq_def]
    by_cases c0 : c = 0
    · subst c0
      simp only [List.map_cons]
      split
      · rename_i h; simp at h
      · rename_i h
        simp only [Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
        obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
        simpa using ih acc
      · rename_i hn h
        simp only [Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
        exact (hn h.1.2.1.symm).elim
      · rename_i h1 h2 h3
        first | exact (h1 _ _ _ rfl).elim | exact (h2 _ _ _ rfl).elim | exact (h3 _ _ _ rfl).elim
    · simp only [List.map_cons]
      split
      · rename_i h; simp at h
      · rename_i h; simp at h; omega
      · rename_i h
        simp only [Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
        simp only [coef_length_nat, Lynx.Except.ok_bind, add_int, sub_int, mul_int]
        have := ih ((e + ndig c - 1, s * c, e) :: acc)
        simp only [List.map_cons] at this
        rw [this]
        simp [c0, sumKey]
      · rename_i h1 h2 h3
        first | exact (h1 _ _ _ _ rfl).elim | exact (h2 _ _ _ _ rfl).elim | exact (h3 _ _ _ _ rfl).elim

/-- The value of an input term of `sum_sign/1` aligned at `B`. -/
def ival (B : Int) (t : Int × Nat × Int) : Int := t.1 * t.2.1 * 10 ^ (t.2.2 - B).toNat

theorem sum_filter_nonzero (B : Int) (inp : List (Int × Nat × Int)) :
    (((inp.filter (fun t => t.2.1 != 0)).map sumKey).map (kval B)).sum = (inp.map (ival B)).sum := by
  induction inp with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨s, c, e⟩ := t
    by_cases c0 : c = 0
    · subst c0; simpa [ival] using ih
    · simp only [List.filter_cons, c0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, ih]
      rfl

theorem key_good (B : Int) (t : Int × Nat × Int) (hs : t.1 = 1 ∨ t.1 = -1) (hB : B ≤ t.2.2) (hc : t.2.1 ≠ 0) :
    KGood B (sumKey t) := by
  obtain ⟨s, c, e⟩ := t
  simp only at hs hB hc
  have hn : (s * (c : Int)).natAbs = c := by rcases hs with rfl | rfl <;> simp
  refine ⟨?_, hB, ndig c, ?_, rfl⟩
  · simp only [sumKey]; rcases hs with rfl | rfl <;> omega
  · simp only [sumKey, hn]; exact ⟨ndig_le c (by omega), ndig_lt c⟩

/-- `sum_sign/1` returns the sign of the exact sum of at most three terms with
signs `1` or `-1`, aligned at any exponent `B` at most theirs. -/
theorem sum_sign1_code (D : Dispatcher) (B : Int) (inp : List (Int × Nat × Int)) (hl : inp.length ≤ 3)
    (hs : ∀ t ∈ inp, t.1 = 1 ∨ t.1 = -1) (hB : ∀ t ∈ inp, B ≤ t.2.2) :
    «sum_sign/1» D (Term.list (inp.map itup)) = .ok (.integer (inp.map (ival B)).sum.sign) := by
  have hl1 : (((inp.filter (fun t => t.2.1 != 0)).map sumKey).reverse).length ≤ 3 := by
    simp only [List.length_reverse, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) hl
  obtain ⟨l', hk, p, srt⟩ := list_keysort_code D _ hl1
  have ht := sum_terms_code inp []
  simp only [List.map_nil, List.append_nil] at ht
  have hl' : (l'.map kterm).length ≤ 3 := by rw [List.length_map, p.length_eq]; exact hl1
  have good : ∀ t ∈ l'.reverse, KGood B t := by
    intro t ht
    have := p.subset (List.mem_reverse.mp ht)
    simp only [List.mem_reverse, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at this
    obtain ⟨u, ⟨hu, hc⟩, rfl⟩ := this
    exact key_good B u (hs u hu) (hB u hu) hc
  rw [«sum_sign/1»]
  simp only [ht, Lynx.Except.ok_bind]
  rw [hk]
  simp only [Lynx.Except.ok_bind]
  rw [reverse_code _ hl', ← List.map_reverse]
  simp only [Lynx.Except.ok_bind]
  rw [sum_sign3 B l'.reverse 0 0 _ (List.pairwise_reverse.mpr srt) good
    (by rw [List.length_reverse, p.length_eq]; omega) (.inl ⟨rfl, rfl⟩)]
  rw [Int.zero_add, perm_sum_map _ (List.reverse_perm l'), perm_sum_map _ p, perm_sum_map _ (List.reverse_perm _),
    sum_filter_nonzero]

end DecimalLaws
