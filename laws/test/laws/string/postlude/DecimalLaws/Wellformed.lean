module

public import DecimalLaws.Read

@[expose] public section

/-!
`parse/1` reads the sign of any text the `string` laws admit and then the unsigned number, which
proves the `parse_well_formed`, `parse_too_many_digits` and `parse_exponent_too_large` laws.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem parse_plain (d : Dispatcher) (S : List UInt8) (hS : S = [] ∨ S = [43]) (b : UInt8) (r : List UInt8)
    (hb : (b.toNat : Int) ≠ 43 ∧ (b.toNat : Int) ≠ 45) :
    Elixir.Decimal.«parse/1» d (bin (S ++ b :: r)) = Elixir.Decimal.«parse_unsign/2» d (bin (b :: r)) limits := by
  rw [parse_bin, Elixir.Decimal.«parse_with_limits/2».eq_def]
  rcases hS with rfl | rfl
  · simp only [List.nil_append, matchInteger_bin_cons, Term.Bitstring.extract_some]
    split
    · rename_i h; simp at h; omega
    split
    · rename_i h; simp at h; omega
    rfl
  · simp [matchInteger_bin_cons, matchTail_bin]

theorem parse_minus_ok (d : Dispatcher) (b : UInt8) (r : List UInt8) (V : Nat) (e : Int) (R : List UInt8)
    (h : Elixir.Decimal.«parse_unsign/2» d (bin (b :: r)) limits = .ok (.tuple #[dec 1 V e, bin R])) :
    Elixir.Decimal.«parse/1» d (bin (45 :: b :: r)) = .ok (.tuple #[dec (-1) V e, bin R]) := by
  rw [parse_bin, Elixir.Decimal.«parse_with_limits/2».eq_def]
  simp [matchInteger_bin_cons, matchTail_bin, h, dec, Term.getMapKeys]
  rfl

theorem parse_minus_err (d : Dispatcher) (b : UInt8) (r : List UInt8)
    (h : Elixir.Decimal.«parse_unsign/2» d (bin (b :: r)) limits = .ok (.atom "error")) :
    Elixir.Decimal.«parse/1» d (bin (45 :: b :: r)) = .ok (.atom "error") := by
  rw [parse_bin, Elixir.Decimal.«parse_with_limits/2».eq_def]
  simp [matchInteger_bin_cons, matchTail_bin, h]

/-- The unsigned text after the sign starts with a digit or a point. -/
theorem body_head (I F tail : List UInt8) (dot : Bool) (dI : ∀ b ∈ I, isDig b) (hdot : dot = false → F = [])
    (ne : I ++ F ≠ []) :
    ∃ b r, I ++ (if dot then 46 :: F else []) ++ tail = b :: r ∧
      (b.toNat : Int) ≠ 43 ∧ (b.toNat : Int) ≠ 45 := by
  cases I with
  | cons b r =>
    have := dI b (by simp)
    simp only [isDig] at this
    exact ⟨b, _, rfl, by omega⟩
  | nil =>
    have : dot = true := by cases dot <;> simp_all
    subst this
    exact ⟨46, F ++ tail, by simp, by decide⟩

theorem text_eq (S I F X R : List UInt8) (dot : Bool) (hdot : dot = false → F = []) :
    S ++ I ++ (if dot then [46] else []) ++ F ++ X ++ R = S ++ (I ++ (if dot then 46 :: F else []) ++ (X ++ R)) := by
  cases dot <;> simp_all

theorem expo_head {exp : Term} {X : List UInt8} {ev : Int} (hX : Expo exp X ev) (R : List UInt8)
    (hR : ∀ b ∈ R.head?, ¬ isDig b ∧ b ≠ 46 ∧ b ≠ 101 ∧ b ≠ 69) :
    ∀ b ∈ (X ++ R).head?, ¬ isDig b ∧ b ≠ 46 := by
  cases hX with
  | none => intro b hb; exact ⟨(hR b (by simpa using hb)).1, (hR b (by simpa using hb)).2.1⟩
  | some m sg E hm hs hE dE =>
    intro b hb
    simp at hb
    subst hb
    rcases hm with rfl | rfl <;> simp [isDig]

theorem parse_text (d : Dispatcher) (S I F X R : List UInt8) (dot : Bool) (exp : Term) (ev : Int)
    (hX : Expo exp X ev) (hS : S = [] ∨ S = [43] ∨ S = [45]) (dI : ∀ b ∈ I, isDig b) (dF : ∀ b ∈ F, isDig b)
    (hdot : dot = false → F = []) (ne : I ++ F ≠ [])
    (hR : ∀ b ∈ R.head?, ¬ isDig b ∧ b ≠ 46 ∧ b ≠ 101 ∧ b ≠ 69)
    (sig : (I ++ F).length - lzc (I ++ F) ≤ 34) :
    Elixir.Decimal.«parse/1» d (bin (S ++ I ++ (if dot then [46] else []) ++ F ++ X ++ R)) =
      .ok (parseResult (if S = [45] then -1 else 1) (val (I ++ F)) ev F.length R) := by
  have hexp := parse_exp_code hX R (fun b hb => ⟨(hR b hb).1, (hR b hb).2.2.1, (hR b hb).2.2.2⟩) F.length
  have hu := parse_unsign_gen d I F (X ++ R) R dot ev dI dF hdot ne (expo_head hX R hR) sig hexp
  obtain ⟨b, r, hbr, hb⟩ := body_head I F (X ++ R) dot dI hdot ne
  rw [text_eq S I F X R dot hdot, hbr]
  rw [hbr] at hu
  rcases hS with rfl | rfl | rfl
  · rw [parse_plain d [] (by simp) b r hb, hu]; simp
  · rw [parse_plain d [43] (by simp) b r hb, hu]; simp
  · simp only [List.singleton_append, ↓reduceIte]
    by_cases hw : -6144 ≤ ev - F.length ∧ ev - F.length ≤ 6144
    · simp only [parseResult, hw, and_self, ↓reduceIte] at hu ⊢
      exact parse_minus_ok d b r _ _ R hu
    · simp only [parseResult, hw, ↓reduceIte] at hu ⊢
      exact parse_minus_err d b r hu

theorem parse_text_many (d : Dispatcher) (S I F X R : List UInt8) (exp : Term) (ev : Int)
    (hX : Expo exp X ev) (hS : S = [] ∨ S = [43] ∨ S = [45]) (dI : ∀ b ∈ I, isDig b) (dF : ∀ b ∈ F, isDig b)
    (hF : F ≠ []) (hR : ∀ b ∈ R.head?, ¬ isDig b ∧ b ≠ 46 ∧ b ≠ 101 ∧ b ≠ 69)
    (sig : 34 < (I ++ F).length - lzc (I ++ F)) :
    Elixir.Decimal.«parse/1» d (bin (S ++ I ++ [46] ++ F ++ X ++ R)) = .ok (.atom "error") := by
  have hu := parse_unsign_many d I F (X ++ R) dI dF hF (fun b hb => (expo_head hX R hR b hb).1) sig
  obtain ⟨b, r, hbr, hb⟩ := body_head I F (X ++ R) true dI (by simp) (by simp [hF])
  have e := text_eq S I F X R true (by simp)
  simp only [↓reduceIte] at e hbr
  rw [e, hbr]
  rw [List.append_assoc, List.cons_append] at hbr
  rw [hbr] at hu
  rcases hS with rfl | rfl | rfl
  · rw [parse_plain d [] (by simp) b r hb, hu]
  · rw [parse_plain d [43] (by simp) b r hb, hu]
  · exact parse_minus_err d b r hu

open Elixir.Decimal.StringLawsTest in
theorem expected_code (S I F : List UInt8) (exp : Term) (X : List UInt8) (ev : Int) (hX : Expo exp X ev)
    (hS : S = [] ∨ S = [43] ∨ S = [45]) (dI : ∀ b ∈ I, isDig b) (dF : ∀ b ∈ F, isDig b) :
    «expected/4» (bin S) (bin I) (bin F) exp =
      .ok (dec (if S = [45] then -1 else 1) (val (I ++ F)) (ev - F.length)) := by
  have v := value_bin (I ++ F) (fun b hb => by
    rcases List.mem_append.mp hb with h | h
    · exact dI b h
    · exact dF b h) 0
  simp only [Int.zero_mul, Int.zero_add] at v
  rcases hS with rfl | rfl | rfl <;>
    simp [«expected/4», bin_lit, eq_bins, binarySegment_bin, append_bin, Except.bind, v, (expo_code hX).1,
      byte_size_bin, Term.true, Term.false]

open Elixir.Decimal.StringLawsTest in
theorem limits_spec (I F : List UInt8) (exp : Term) (X : List UInt8) (ev : Int) (hX : Expo exp X ev)
    (h : «within_limits?/3» (bin I) (bin F) exp = .ok (.atom "true")) :
    (I ++ F).length - lzc (I ++ F) ≤ 34 ∧ -6144 ≤ ev - F.length ∧ ev - F.length ≤ 6144 := by
  simp [«within_limits?/3», binarySegment_bin, append_bin, Except.bind, significant_bin, (expo_code hX).1,
    byte_size_bin, Erlang.erlang.«abs/1»] at h
  simp only [List.length_append]
  omega

open Elixir.Decimal.StringLawsTest in
theorem parse_well_formed (sign int dot frac exp rest : Term)
    (requires : «parse_well_formed:requires/6» sign int dot frac exp rest = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_well_formed:ensures/6» Erlang.program.fun_table depth sign int dot frac exp rest =
        .ok Term.true := by
  simp only [«parse_well_formed:requires/6», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨hsyn, hlim⟩ := requires
  obtain ⟨S, I, F, R, d, X, ev, rfl, rfl, rfl, rfl, rfl, hX, hS, dI, dF, hdot, ne, hR⟩ :=
    syntax_spec _ _ _ _ _ _ hsyn
  obtain ⟨sig, lo, hi⟩ := limits_spec I F exp X ev hX hlim
  refine ⟨0, fun depth _ => ?_⟩
  have hp := parse_text (Dispatcher.ofTable Erlang.program.fun_table depth) S I F X R d exp ev hX hS dI dF hdot
    ne hR sig
  simp only [parseResult, lo, hi, and_self, ↓reduceIte] at hp
  simp only [Lynx.apply_eq, «parse_well_formed:ensures/6», text_code S I F R X d exp ev hX, Lynx.Except.ok_bind, hp,
    expected_code S I F exp X ev hX hS dI dF]
  exact Erlang.erlang.«==/2_self» _

open Elixir.Decimal.StringLawsTest in
theorem parse_too_many_digits (sign int frac exp rest : Term)
    (requires : «parse_too_many_digits:requires/5» sign int frac exp rest = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_too_many_digits:ensures/5» Erlang.program.fun_table depth sign int frac exp rest =
        .ok Term.true := by
  simp only [«parse_too_many_digits:requires/5», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨hsyn, hne⟩, hsig⟩ := requires
  obtain ⟨S, I, F, R, d, X, ev, rfl, rfl, hd, rfl, rfl, hX, hS, dI, dF, -, -, hR⟩ :=
    syntax_spec _ _ _ _ _ _ hsyn
  have d1 : d = true := by
    cases d
    · exact absurd hd (by simp [boolT])
    · rfl
  subst d1
  simp only [bin_lit, ne_bins] at hne
  have hF : F ≠ [] := by intro e; simp [e, Term.false] at hne
  simp [binarySegment_bin, append_bin, Except.bind, significant_bin] at hsig
  refine ⟨0, fun depth _ => ?_⟩
  have hp := parse_text_many (Dispatcher.ofTable Erlang.program.fun_table depth) S I F X R exp ev hX hS dI dF hF
    hR (by simp only [List.length_append]; omega)
  have ht := text_code S I F R X true exp ev hX
  simp only [boolT, ↓reduceIte] at ht
  simp only [Lynx.apply_eq, «parse_too_many_digits:ensures/5», ht, Lynx.Except.ok_bind, hp]
  exact Erlang.erlang.«==/2_self» _

open Elixir.Decimal.StringLawsTest in
theorem parse_exponent_too_large (sign int dot frac exp rest : Term)
    (requires : «parse_exponent_too_large:requires/6» sign int dot frac exp rest = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «parse_exponent_too_large:ensures/6» Erlang.program.fun_table depth sign int dot frac exp rest =
        .ok Term.true := by
  simp only [«parse_exponent_too_large:requires/6», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨hsyn, hsig⟩, hexp⟩ := requires
  obtain ⟨S, I, F, R, d, X, ev, rfl, rfl, rfl, rfl, rfl, hX, hS, dI, dF, hdot, ne, hR⟩ :=
    syntax_spec _ _ _ _ _ _ hsyn
  simp [binarySegment_bin, append_bin, Except.bind, significant_bin] at hsig
  simp [(expo_code hX).1, byte_size_bin, Erlang.erlang.«abs/1»] at hexp
  refine ⟨0, fun depth _ => ?_⟩
  have hp := parse_text (Dispatcher.ofTable Erlang.program.fun_table depth) S I F X R d exp ev hX hS dI dF hdot
    ne hR (by simp only [List.length_append]; omega)
  have nw : ¬ (-6144 ≤ ev - F.length ∧ ev - F.length ≤ 6144) := by omega
  simp only [parseResult, nw, ↓reduceIte] at hp
  simp only [Lynx.apply_eq, «parse_exponent_too_large:ensures/6», text_code S I F R X d exp ev hX,
    Lynx.Except.ok_bind, hp]
  exact Erlang.erlang.«==/2_self» _

end DecimalLaws
