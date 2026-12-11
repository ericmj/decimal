module

public import DecimalLaws.Law
public import DecimalLaws.Text

@[expose] public section

/-!
`parse/1` on any text the `string` laws admit: a sign, integer digits, an optional point and
fraction digits, an optional exponent and a rest that can't continue the number. Leading zeros
don't count toward the digit limits, and the exponent digits are rejected by their count before
they are read when there are more than the largest allowed exponent has.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem lzc_split (l : List UInt8) : l = List.replicate (lzc l) 48 ++ l.drop (lzc l) := by
  induction l with
  | nil => rfl
  | cons b r ih =>
    simp only [lzc]
    split
    · rename_i h; subst h
      simp only [List.replicate_succ, List.cons_append, List.drop_succ_cons]
      exact congrArg _ ih
    · simp

theorem lzc_drop_head (l : List UInt8) (h : lzc l < l.length) :
    ∃ b r, l.drop (lzc l) = b :: r ∧ b ≠ 48 := by
  induction l with
  | nil => simp at h
  | cons b r ih =>
    simp only [lzc] at h ⊢
    split
    · rename_i hb
      simp only [hb, ↓reduceIte, List.length_cons] at h
      simpa using ih (by omega)
    · rename_i hb
      exact ⟨b, r, by simp, hb⟩

theorem foldl_lt (l : List UInt8) (hl : ∀ b ∈ l, isDig b) (acc : Nat) :
    l.foldl (fun v b => v * 10 + (b.toNat - 48)) acc < (acc + 1) * 10 ^ l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons b r ih =>
    have hb := hl b (by simp)
    simp only [isDig] at hb
    simp only [List.foldl_cons, List.length_cons]
    have := ih (fun x hx => hl x (by simp [hx])) (acc * 10 + (b.toNat - 48))
    have le : (acc * 10 + (b.toNat - 48) + 1) * 10 ^ r.length ≤ (acc + 1) * 10 * 10 ^ r.length :=
      Nat.mul_le_mul_right _ (by omega)
    have eq : (acc + 1) * 10 ^ (r.length + 1) = (acc + 1) * 10 * 10 ^ r.length := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (10 ^ _) 10, ← Nat.mul_assoc]
    omega

theorem val_lt (l : List UInt8) (hl : ∀ b ∈ l, isDig b) : val l < 10 ^ (l.length - lzc l) := by
  have e := lzc_split l
  have hv : val l = val (l.drop (lzc l)) := by
    conv => lhs; rw [e]
    exact val_replicate _ _
  rw [hv]
  have := foldl_lt (l.drop (lzc l)) (fun b hb => hl b (List.mem_of_mem_drop hb)) 0
  simpa [val] using this

theorem val_ge (l : List UInt8) (hl : ∀ b ∈ l, isDig b) (h : lzc l < l.length) :
    10 ^ (l.length - lzc l - 1) ≤ val l := by
  have e := lzc_split l
  have hv : val l = val (l.drop (lzc l)) := by
    conv => lhs; rw [e]
    exact val_replicate _ _
  obtain ⟨b, r, hd, hb⟩ := lzc_drop_head l h
  have len : r.length = l.length - lzc l - 1 := by
    have := congrArg List.length hd
    simp at this; omega
  have db := hl b (List.mem_of_mem_drop (by rw [hd]; simp))
  simp only [isDig] at db
  have b49 : 1 ≤ b.toNat - 48 := by
    have : b.toNat ≠ 48 := fun c => hb (UInt8.toNat_inj.mp (by simpa using c))
    omega
  rw [hv, hd, ← len]
  simp only [val, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  rw [foldl_acc]
  have := Nat.mul_le_mul_right (10 ^ r.length) b49
  omega

theorem no_exp_code (t : Term) (fs : Nat) :
    Elixir.Decimal.«no_exp/3» t (.integer fs) (.integer 6144) =
      .ok (if fs ≤ 6144 then .tuple #[.atom "ok", .integer (-(fs : Int)), t] else .atom "error") := by
  by_cases h : fs ≤ 6144
  · simp (disch := omega) [Elixir.Decimal.«no_exp/3», Elixir.Decimal.«within_exponent_limit?/2»,
      Erlang.erlang.«abs/1», ite_t, h]
    rfl
  · simp (disch := omega) [Elixir.Decimal.«no_exp/3», Elixir.Decimal.«within_exponent_limit?/2»,
      Erlang.erlang.«abs/1», ite_f, h]

theorem within_code (x : Int) :
    Elixir.Decimal.«within_exponent_limit?/2» (.integer x) (.integer 6144) =
      .ok (if -6144 ≤ x ∧ x ≤ 6144 then Term.true else Term.false) := by
  by_cases h : -6144 ≤ x ∧ x ≤ 6144
  · simp (disch := omega) [Elixir.Decimal.«within_exponent_limit?/2», Erlang.erlang.«abs/1», ite_t, h]
  · simp (disch := omega) [Elixir.Decimal.«within_exponent_limit?/2», Erlang.erlang.«abs/1», ite_f, h]

/-- What `parse_exp/3` returns for an exponent `ev` after `fs` fraction digits and the rest `R`. -/
def expResult (ev : Int) (fs : Nat) (R : List UInt8) : Term :=
  if -6144 ≤ ev - fs ∧ ev - fs ≤ 6144 then .tuple #[.atom "ok", .integer (ev - fs), bin R] else .atom "error"

theorem exp_value_code (E R : List UInt8) (acc : Int) (neg : Bool) (fs : Nat)
    (dE : ∀ b ∈ E, isDig b) (inv : Inv E acc) :
    Elixir.Decimal.«exp_value/8» (bin (E ++ R)) (.integer E.length) (.integer (lzc E)) (.integer acc)
        (boolT neg) (bin R) (.integer fs) (.integer 6144) =
      .ok (expResult (if neg then -(val E : Int) else val E) fs R) := by
  have lz := lzc_le E
  have cl := coef_length_code (6144 + fs)
  have e : ((6144 + fs : Nat) : Int) = 6144 + (fs : Int) := by omega
  rw [e] at cl
  have lt := dg_lt (6144 + fs)
  have ub := val_lt E dE
  generalize (dg (6144 + fs)).length = L at cl lt
  by_cases big : L < E.length - lzc E
  · have ge := val_ge E dE (by omega)
    have := pow_mono L (E.length - lzc E - 1) (by omega)
    have nr : ¬ (-6144 ≤ (if neg then -(val E : Int) else val E) - fs ∧
        (if neg then -(val E : Int) else val E) - fs ≤ 6144) := by
      cases neg <;> simp <;> omega
    have gt : (L : Int) < (E.length : Int) - (lzc E : Int) := by omega
    simp [Elixir.Decimal.«exp_value/8», Erlang.erlang.«abs/1», cl, gt, expResult, nr]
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
    have ex : Elixir.Decimal.«exponent/3» (.integer (val E)) (boolT neg) (.integer fs) =
        .ok (.integer ((if neg then -(val E : Int) else val E) - fs)) := by
      cases neg <;> simp [Elixir.Decimal.«exponent/3», boolT, Erlang.erlang.«-/1»]
    generalize (if neg then -(val E : Int) else val E) = v at ex
    by_cases hw : -6144 ≤ v - fs ∧ v - fs ≤ 6144 <;>
      simp [Elixir.Decimal.«exp_value/8», Erlang.erlang.«abs/1», cl, ngt, dv, ex, within_code, expResult, hw, Term.true, Term.false]

theorem parse_exp_code {exp : Term} {X : List UInt8} {ev : Int} (hX : Expo exp X ev) (R : List UInt8)
    (hR : ∀ b ∈ R.head?, ¬ isDig b ∧ b ≠ 101 ∧ b ≠ 69) (fs : Nat) :
    Elixir.Decimal.«parse_exp/3» (bin (X ++ R)) (.integer fs) (.integer 6144) = .ok (expResult ev fs R) := by
  have nx : expResult 0 fs R = if fs ≤ 6144 then .tuple #[.atom "ok", .integer (-(fs : Int)), bin R]
      else .atom "error" := by
    by_cases h : fs ≤ 6144
    · simp [expResult, h]; omega
    · simp [expResult, h]; omega
  cases hX with
  | none =>
    rw [Elixir.Decimal.«parse_exp/3», nx]
    cases R with
    | nil => simp [matchInteger_bin_nil, no_exp_code]
    | cons b r =>
      obtain ⟨-, h1, h2⟩ := hR b (by simp)
      have n1 : ¬ ((b.toNat : Int) = 101) := fun c => h1 (UInt8.toNat_inj.mp (by simp; omega))
      have n2 : ¬ ((b.toNat : Int) = 69) := fun c => h2 (UInt8.toNat_inj.mp (by simp; omega))
      simp [matchInteger_bin_cons, matchTail_bin, n1, n2, no_exp_code]
  | some m sg E hm hs hE dE =>
    obtain ⟨acc, hp, inv⟩ := pdc_start E R dE (fun b hb => (hR b hb).1)
    have ev := exp_value_code E R acc (decide (sg = [45])) fs dE inv
    simp only [List.cons_append, List.append_assoc]
    rw [Elixir.Decimal.«parse_exp/3»]
    have L : E.length ≠ 0 := by simpa using hE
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

theorem pc_lead (F tail : List UInt8) (acc i f g : Int) (hF : F ≠ []) (dF : ∀ b ∈ F, isDig b)
    (inv : Inv F acc) (hi : i = 0) (hf : f = F.length) (hg : g = F.length - lzc F) :
    Elixir.Decimal.«parse_coef/5» (bin (46 :: (F ++ tail))) (.integer i) (.integer f) (.integer g) (.integer acc) =
      .ok (.integer (val F)) := by
  subst hi hf hg
  have lz := lzc_le F
  have L : F.length ≠ 0 := by simpa using hF
  rw [Elixir.Decimal.«parse_coef/5».eq_def]
  by_cases small : F.length - lzc F ≤ 17
  · have : (F.length : Int) - (lzc F : Int) ≤ 17 := by omega
    simp [this, inv small]
  have : ¬ (F.length : Int) - (lzc F : Int) ≤ 17 := by omega
  simp only [Erlang.erlang.«=</2_integers», this, ↓reduceIte, Term.false, guard_false]
  have g : (F.length : Int) - (lzc F : Int) ≤ F.length := by omega
  have ne : F.drop (lzc F) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have dd : ∀ b ∈ F.drop (lzc F), isDig b := fun b hb => dF b (List.mem_of_mem_drop hb)
  have v := binary_to_integer_digits _ ne dd
  have p : Erlang.erlang.«binary_part/3» (bin (46 :: (F ++ tail)))
      (.integer (1 + (F.length : Int) - ((F.length : Int) - (lzc F : Int))))
      (.integer ((F.length : Int) - (lzc F : Int))) = .ok (bin (F.drop (lzc F))) := by
    have := binary_part_bin (46 :: (F ++ tail)) (lzc F + 1) (F.length - lzc F) (by simp; omega)
    have e1 : ((lzc F + 1 : Nat) : Int) = 1 + (F.length : Int) - ((F.length : Int) - (lzc F : Int)) := by omega
    have e2 : ((F.length - lzc F : Nat) : Int) = (F.length : Int) - (lzc F : Int) := by omega
    rw [e1, e2] at this
    rw [this]
    congr 2
    rw [List.drop_succ_cons, List.drop_append_of_le_length lz, List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  split
  · rename_i h; simp at h; first | omega | simp_all
  · simp [g, p, v, val_drop_lzc]

/-- What `parse/1` returns for the sign `s`, the digits `V`, the exponent `ev` after `fs` fraction
digits and the rest `R`. -/
def parseResult (s : Int) (V : Nat) (ev : Int) (fs : Nat) (R : List UInt8) : Term :=
  if -6144 ≤ ev - fs ∧ ev - fs ≤ 6144 then .tuple #[dec s V (ev - fs), bin R] else .atom "error"

theorem parse_unsign_gen (d : Dispatcher) (I F tail R : List UInt8) (dot : Bool) (ev : Int)
    (dI : ∀ b ∈ I, isDig b) (dF : ∀ b ∈ F, isDig b) (hdot : dot = false → F = []) (ne : I ++ F ≠ [])
    (htail : ∀ b ∈ tail.head?, ¬ isDig b ∧ b ≠ 46)
    (sig : (I ++ F).length - lzc (I ++ F) ≤ 34)
    (hexp : Elixir.Decimal.«parse_exp/3» (bin tail) (.integer F.length) (.integer 6144) =
      .ok (expResult ev F.length R)) :
    Elixir.Decimal.«parse_unsign/2» d (bin (I ++ (if dot then 46 :: F else []) ++ tail)) limits =
      .ok (parseResult 1 (val (I ++ F)) ev F.length R) := by
  obtain ⟨b, r, hbr, hb⟩ : ∃ b r, I ++ (if dot then 46 :: F else []) ++ tail = b :: r ∧
      (b.toNat : Int) ≠ 105 ∧ (b.toNat : Int) ≠ 73 ∧ (b.toNat : Int) ≠ 110 ∧ (b.toNat : Int) ≠ 78 := by
    cases I with
    | cons b r =>
      have := dI b (by simp)
      simp only [isDig] at this
      exact ⟨b, _, rfl, by omega⟩
    | nil =>
      have : dot = true := by cases dot <;> simp_all
      subst this
      exact ⟨46, F ++ tail, by simp, by decide⟩
  rw [Elixir.Decimal.«parse_unsign/2», hbr]
  simp only [matchInteger_bin_cons, Term.Bitstring.extract_some, matchBinary_bin _ 7 (by decide),
    matchBinary_bin _ 2 (by decide), extract_ite]
  have n : ∀ k : Int, (k = 105 ∨ k = 73 ∨ k = 110 ∨ k = 78) → (compare (b.toNat : Int) k = .eq) = False := by
    intro k hk; simp; omega
  simp only [matchTail_bin, Term.isMember_cons, Term.isMember_nil, Term.compareExact_integers, guard_false,
    n 105 (by simp), n 73 (by simp), n 110 (by simp), n 78 (by simp), ↓reduceIte, ite_self]
  rw [← hbr]
  clear n hb hbr b r
  have lmax : Term.getMapKeys [.atom "max_digits"] limits = [.integer 34] := by simp [limits, Term.getMapKeys]
  have lexp : Term.getMapKeys [.atom "max_exponent"] limits = [.integer 6144] := by simp [limits, Term.getMapKeys]
  have lz := lzc_le (I ++ F)
  have L : (I ++ F).length ≠ 0 := by simpa using ne
  have hexp' : ∀ f : Int, f = F.length → Elixir.Decimal.«parse_exp/3» (bin tail) (.integer f) (.integer 6144) =
      .ok (expResult ev F.length R) := by
    intro f hf; subst hf; exact hexp
  cases dot
  · have F0 := hdot rfl
    subst F0
    simp only [List.append_nil, Bool.false_eq_true, ↓reduceIte] at *
    obtain ⟨acc, hp, inv⟩ := pdc_start I tail dI (fun b hb => (htail b hb).1)
    have I0 : I ≠ [] := by simpa using ne
    rw [hp]
    simp only [Lynx.Except.ok_bind]
    cases tail with
    | nil =>
      have pc := pc_nodot I [] acc
      simp only [List.append_nil] at pc
      simp (disch := first | omega | simp) [I0, matchInteger_bin_nil, lmax, lexp,
        Elixir.Decimal.«exceeds_limit?/2», ite_f, Erlang.erlang.«/=/2», hexp', pc _ _ _ I0 dI inv]
      by_cases hw : -6144 ≤ ev ∧ ev ≤ 6144 <;> simp [expResult, parseResult, hw]
    | cons c t =>
      have hc := (htail c (by simp)).2
      have hc' : (c.toNat : Int) ≠ 46 := fun e => hc (UInt8.toNat_inj.mp (by simp; omega))
      simp only [matchInteger_bin_cons, Term.Bitstring.extract_some]
      split
      · rename_i h; simp at h; omega
      simp (disch := first | omega | simp) [I0, lmax, lexp,
        Elixir.Decimal.«exceeds_limit?/2», ite_f, Erlang.erlang.«/=/2», hexp', pc_nodot I _ acc _ _ _ I0 dI inv]
      by_cases hw : -6144 ≤ ev ∧ ev ≤ 6144 <;> simp [expResult, parseResult, hw]
  · simp only [↓reduceIte, List.append_assoc, List.cons_append]
    obtain ⟨acc, hp, inv⟩ := pdc_start I (46 :: (F ++ tail)) dI (by simp [isDig])
    rw [hp]
    simp only [Lynx.Except.ok_bind]
    obtain ⟨acc2, hq, inv2⟩ := pdc_code F tail I acc dF (fun b hb => (htail b hb).1) inv
    simp only [List.length_append] at sig lz hq L
    by_cases I0 : I = []
    · subst I0
      have F0 : F ≠ [] := by simpa using ne
      simp only [List.nil_append, List.length_nil, lzc, Nat.zero_add, Int.natCast_zero] at hq sig lz L ⊢
      simp (disch := first | omega | simp) [matchInteger_bin_cons, matchTail_bin, hq, lmax, lexp,
        Elixir.Decimal.«exceeds_limit?/2», ite_f, Erlang.erlang.«/=/2», hexp', pc_lead F tail acc2 _ _ _ F0 dF inv2]
      by_cases hw : -6144 ≤ ev - F.length ∧ ev - F.length ≤ 6144 <;> simp [expResult, parseResult, hw]
    · simp (disch := first | omega | simp) [matchInteger_bin_cons, matchTail_bin, hq, lmax, lexp,
        Elixir.Decimal.«exceeds_limit?/2», ite_f, Erlang.erlang.«/=/2», hexp', pc_dot I F tail acc2 _ _ _ I0 dI dF inv2]
      by_cases hw : -6144 ≤ ev - F.length ∧ ev - F.length ≤ 6144 <;> simp [expResult, parseResult, hw]

theorem parse_unsign_many (d : Dispatcher) (I F tail : List UInt8)
    (dI : ∀ b ∈ I, isDig b) (dF : ∀ b ∈ F, isDig b) (hF : F ≠ [])
    (htail : ∀ b ∈ tail.head?, ¬ isDig b) (sig : 34 < (I ++ F).length - lzc (I ++ F)) :
    Elixir.Decimal.«parse_unsign/2» d (bin (I ++ 46 :: (F ++ tail))) limits = .ok (.atom "error") := by
  obtain ⟨b, r, hbr, hb⟩ : ∃ b r, I ++ 46 :: (F ++ tail) = b :: r ∧
      (b.toNat : Int) ≠ 105 ∧ (b.toNat : Int) ≠ 73 ∧ (b.toNat : Int) ≠ 110 ∧ (b.toNat : Int) ≠ 78 := by
    cases I with
    | cons b r =>
      have := dI b (by simp)
      simp only [isDig] at this
      exact ⟨b, _, rfl, by omega⟩
    | nil => exact ⟨46, F ++ tail, by simp, by decide⟩
  rw [Elixir.Decimal.«parse_unsign/2», hbr]
  simp only [matchInteger_bin_cons, Term.Bitstring.extract_some, matchBinary_bin _ 7 (by decide),
    matchBinary_bin _ 2 (by decide), extract_ite]
  have n : ∀ k : Int, (k = 105 ∨ k = 73 ∨ k = 110 ∨ k = 78) → (compare (b.toNat : Int) k = .eq) = False := by
    intro k hk; simp; omega
  simp only [matchTail_bin, Term.isMember_cons, Term.isMember_nil, Term.compareExact_integers, guard_false,
    n 105 (by simp), n 73 (by simp), n 110 (by simp), n 78 (by simp), ↓reduceIte, ite_self]
  rw [← hbr]
  clear n hb hbr b r
  have lmax : Term.getMapKeys [.atom "max_digits"] limits = [.integer 34] := by simp [limits, Term.getMapKeys]
  have lz := lzc_le (I ++ F)
  have LF : F.length ≠ 0 := by simpa using hF
  obtain ⟨acc, hp, inv⟩ := pdc_start I (46 :: (F ++ tail)) dI (by simp [isDig])
  rw [hp]
  simp only [Lynx.Except.ok_bind]
  obtain ⟨acc2, hq, -⟩ := pdc_code F tail I acc dF htail inv
  simp only [List.length_append] at sig lz hq
  by_cases I0 : I = []
  · subst I0
    simp only [List.length_nil, lzc, Nat.zero_add, Int.natCast_zero, List.nil_append] at hq sig lz ⊢
    simp (disch := first | omega | simp) [matchInteger_bin_cons, matchTail_bin, hq, lmax,
      Elixir.Decimal.«exceeds_limit?/2», Erlang.erlang.«/=/2», Elixir.Decimal.«parse_integer_trailing_zeros/6»,
      hF, ite_t]
  · simp (disch := first | omega | simp) [matchInteger_bin_cons, matchTail_bin, hq, lmax,
      Elixir.Decimal.«exceeds_limit?/2», Erlang.erlang.«/=/2», Elixir.Decimal.«parse_integer_trailing_zeros/6»,
      ite_t, ite_f]

end DecimalLaws
