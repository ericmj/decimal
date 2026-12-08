module

public import DecimalLaws.Cast

@[expose] public section

/-!
`integer_to_decimal_binary/1` writes the digits `integer_to_binary/1` writes for every natural
number. Above `10 ^ 2000`, `integer_to_decimal_iodata/3` splits the number on `10 ^ low` and
writes the high part, then the low part zero padded to `low` digits: `pad n k` is the text of `n`
padded to `k` digits, and the text of `h * 10 ^ L + l` is the text of `h` followed by `pad l L`.
That proves the `to_string_integer` law.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

/-- The digits of `n` with zeros in front up to `k` digits. -/
def pad (n k : Nat) : List UInt8 := List.replicate (k - (dg n).length) 48 ++ dg n

theorem dg_small (l : Nat) (h : l < 10) : dg l = [UInt8.ofNat (48 + l)] := by
  rw [dg_eq]; simp [h]

theorem pad_len (l L : Nat) (hL : 1 ≤ L) (hl : l < 10 ^ L) : (pad l L).length = L := by
  have := dg_len_le l L hL hl
  simp [pad]; omega

theorem pad_succ (l L : Nat) (hL : 1 ≤ L) (hl : l < 10 ^ (L + 1)) :
    pad l (L + 1) = pad (l / 10) L ++ [UInt8.ofNat (48 + l % 10)] := by
  by_cases small : l < 10
  · have h0 : l / 10 = 0 := by omega
    have hm : l % 10 = l := by omega
    rw [h0, hm]
    simp only [pad, dg_small l small, dg_zero, List.length_singleton]
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    simp only [Nat.add_sub_cancel, List.replicate_succ', List.append_assoc, List.singleton_append]
  · have hd : dg l = dg (l / 10) ++ [UInt8.ofNat (48 + l % 10)] := by rw [dg_eq]; simp [small]
    have hlen : (dg l).length = (dg (l / 10)).length + 1 := by rw [hd]; simp
    unfold pad
    rw [hlen, hd, show L + 1 - ((dg (l / 10)).length + 1) = L - (dg (l / 10)).length by omega,
      List.append_assoc]

theorem dg_split_succ (h l m : Nat) (hh : 1 ≤ h) (hl : l < 10 ^ (m + 1)) :
    dg (h * 10 ^ (m + 1) + l) = dg h ++ pad l (m + 1) := by
  induction m generalizing l with
  | zero =>
    have hl' : l < 10 := by simpa using hl
    rw [dg_eq]
    have nb : ¬ h * 10 ^ (0 + 1) + l < 10 := by simp; omega
    simp only [nb, ↓reduceIte]
    have e1 : (h * 10 ^ (0 + 1) + l) / 10 = h := by simp; omega
    have e2 : (h * 10 ^ (0 + 1) + l) % 10 = l := by simp; omega
    rw [e1, e2]
    simp [pad, dg_small l hl']
  | succ m ih =>
    have p : 10 ^ (m + 1 + 1) = 10 ^ (m + 1) * 10 := by rw [Nat.pow_succ]
    have hpos : 1 ≤ 10 ^ (m + 1) := one_le_pow10 _
    obtain ⟨X, hX⟩ : ∃ X, X = h * 10 ^ (m + 1) := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by rw [hX]; exact Nat.le_trans hpos (Nat.le_mul_of_pos_left _ hh)
    have hm : h * 10 ^ (m + 1 + 1) + l = X * 10 + l := by rw [p, hX, Nat.mul_assoc]
    rw [hm, dg_eq]
    have nb : ¬ X * 10 + l < 10 := by omega
    have e1 : (X * 10 + l) / 10 = h * 10 ^ (m + 1) + l / 10 := by rw [← hX]; omega
    have e2 : (X * 10 + l) % 10 = l % 10 := by omega
    simp only [nb, ↓reduceIte, e1, e2]
    rw [ih (l / 10) (by rw [p] at hl; omega), pad_succ l (m + 1) (by omega) hl, List.append_assoc]

theorem dg_split (h l L : Nat) (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : l < 10 ^ L) :
    dg (h * 10 ^ L + l) = dg h ++ pad l L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  exact dg_split_succ h l m hh hl

theorem pad_split (h l K L : Nat) (hK : 1 ≤ K) (hL : 1 ≤ L) (hh : h < 10 ^ K) (hl : l < 10 ^ L) :
    pad (h * 10 ^ L + l) (K + L) = pad h K ++ pad l L := by
  have ll := dg_len_le l L hL hl
  rcases Nat.eq_zero_or_pos h with rfl | pos
  · simp only [Nat.zero_mul, Nat.zero_add, pad, dg_zero, List.length_singleton]
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have : m + 1 + L - (dg l).length = m + 1 + (L - (dg l).length) := by omega
    rw [this, ← List.replicate_append_replicate, List.replicate_succ']
    simp
  · have lh := dg_len_le h K hK hh
    have pl := pad_len l L hL hl
    have e := dg_split h l L hL pos hl
    calc pad (h * 10 ^ L + l) (K + L)
        = List.replicate (K + L - (dg (h * 10 ^ L + l)).length) 48 ++ dg (h * 10 ^ L + l) := rfl
      _ = List.replicate (K - (dg h).length) 48 ++ (dg h ++ pad l L) := by
        rw [e, List.length_append, pl, show K + L - ((dg h).length + L) = K - (dg h).length by omega]
      _ = pad h K ++ pad l L := by simp [pad]

theorem iodata_cons_any (a rest : Term) (na : ∀ i, a ≠ .integer i) :
    iodataBytes (.cons a rest) = (iodataBytes a).bind (fun f => (iodataBytes rest).map (fun r => f ++ r)) := by
  cases a <;> simp at na <;> simp [iodataBytes] <;> cases iodataBytes rest <;> simp_all <;> rfl

theorem bin_ne_integer (l : List UInt8) : ∀ i, bin l ≠ .integer i := by
  intro i h; cases h

theorem iodata_code (k : Nat) : ∀ (n : Nat) (p : Bool), 1 ≤ k → n < 10 ^ k → (p = false → 10 ^ (k - 1) ≤ n) →
    ∃ t, Elixir.Decimal.«integer_to_decimal_iodata/3» (.integer n) (.integer k)
        (.atom (if p then "true" else "false")) = .ok t ∧ (∀ i, t ≠ .integer i) ∧
      iodataBytes t = some ⟨(if p then pad n k else dg n).toArray⟩ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro n p hk hn hp
  rw [Elixir.Decimal.«integer_to_decimal_iodata/3».eq_def]
  by_cases leaf : k ≤ 1024
  · have hl := dg_len_le n k hk hn
    have hk' : (k : Int) ≤ 1024 := by omega
    cases p
    · refine ⟨bin (dg n), ?_, bin_ne_integer _, iodata_bin _⟩
      simp [le_t hk', integer_to_binary_nat]
    · refine ⟨Term.list [bin (List.replicate (k - (dg n).length) 48), bin (dg n)], ?_, ?_, ?_⟩
      · have z := zeroes_code ((k : Int) - (dg n).length) (by omega) (by omega)
        have e : ((k : Int) - (dg n).length).toNat = k - (dg n).length := by omega
        rw [e] at z
        simp [le_t hk', integer_to_binary_nat, byte_size_bin, z]
      · intro i h; cases h
      · simp [Term.list, iodata_cons_bin, iodata_nil, mk_append, pad]
        apply ByteArray.ext
        simp [ByteArray.data_append]
  · have hk' : ¬ (k : Int) ≤ 1024 := by omega
    obtain ⟨L, hL⟩ : ∃ L, L = k / 2 := ⟨_, rfl⟩
    have L1 : 1 ≤ L := by omega
    have pk : 10 ^ k = 10 ^ (k - L) * 10 ^ L := by rw [← Nat.pow_add]; congr 1; omega
    have pos : 0 < 10 ^ L := Nat.pos_of_ne_zero (by simp)
    have hdiv : n / 10 ^ L < 10 ^ (k - L) := by
      rw [Nat.div_lt_iff_lt_mul pos, ← pk]; exact hn
    have hmod : n % 10 ^ L < 10 ^ L := Nat.mod_lt _ pos
    obtain ⟨t1, e1, n1, b1⟩ := ih (k - L) (by omega) (n / 10 ^ L) p (by omega) hdiv (by
      intro hp'
      have := hp hp'
      rw [Nat.le_div_iff_mul_le pos, ← Nat.pow_add]
      have : k - L - 1 + L = k - 1 := by omega
      rwa [this])
    obtain ⟨t2, e2, n2, b2⟩ := ih L (by omega) (n % 10 ^ L) true L1 hmod (by simp)
    refine ⟨Term.list [t1, t2], ?_, ?_, ?_⟩
    · have c1 : ((n : Int) / ((10 ^ L : Nat) : Int)) = ((n / 10 ^ L : Nat) : Int) := by push_cast; rfl
      have c2 : ((n : Int) % ((10 ^ L : Nat) : Int)) = ((n % 10 ^ L : Nat) : Int) := by push_cast; rfl
      have dk : (k : Int) / 2 = (L : Int) := by omega
      have sk : (k : Int) - L = ((k - L : Nat) : Int) := by omega
      have p10 : ((10 : Int) ^ L) = ((10 ^ L : Nat) : Int) := by push_cast; rfl
      simp only [le_f hk', Term.false, guard_false]
      rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), dk]
      simp only [Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers», sk, pow10_nat, p10]
      rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by omega), Erlang.erlang.«rem/2_nonneg» _ _ (by omega) (by omega),
        c1, c2]
      simp only [Lynx.Except.ok_bind, e1]
      simp only [↓reduceIte] at e2
      rw [e2]
      rfl
    · intro i h; cases h
    · rw [Term.list, Term.list, Term.list, iodata_cons_any _ _ n1, iodata_cons_any _ _ n2, b1, b2, iodata_nil]
      have hsplit : n = n / 10 ^ L * 10 ^ L + n % 10 ^ L := (Nat.div_add_mod' n (10 ^ L)).symm
      cases p
      · have h1 : 1 ≤ n / 10 ^ L := by
          have := hp rfl
          rw [Nat.le_div_iff_mul_le pos, Nat.one_mul]
          exact Nat.le_trans (pow_mono L (k - 1) (by omega)) this
        have := dg_split (n / 10 ^ L) (n % 10 ^ L) L L1 h1 hmod
        rw [← hsplit] at this
        simp [this, mk_append]
      · have := pad_split (n / 10 ^ L) (n % 10 ^ L) (k - L) L (by omega) L1 hdiv hmod
        rw [← hsplit, show k - L + L = k by omega] at this
        simp [this, mk_append]

theorem integer_to_decimal_binary_nat (c : Nat) :
    Elixir.Decimal.«integer_to_decimal_binary/1» (.integer c) = .ok (bin (dg c)) := by
  rw [Elixir.Decimal.«integer_to_decimal_binary/1»]
  simp only [Erlang.erlang.«</2_integers», guard_ite]
  split
  · exact integer_to_binary_nat c
  · rename_i big
    have pos : 1 ≤ c := by omega
    obtain ⟨t, e, _, b⟩ := iodata_code (ndig c) c false (ndig_pos c) (ndig_lt c) (fun _ => ndig_le c pos)
    simp only [Bool.false_eq_true, ↓reduceIte] at e b
    simp only [idc1 c pos, Lynx.Except.ok_bind, e]
    exact iolist_bin _ b

theorem check_integer_code (s : Int) (c : Nat) (ty : String) (hty : ty = "scientific" ∨ ty = "normal")
    (hc : c < 10 ^ 6178) :
    Elixir.Decimal.«check_to_string_max_digits!/3» (newI s c) (.atom ty) (.integer 6179) = .ok (.atom "nil") := by
  have L2 : (dg c).length ≤ 6178 := dg_len_le c 6178 (by decide) hc
  rcases hty with rfl | rfl <;>
  · simp [Elixir.Decimal.«check_to_string_max_digits!/3», Elixir.Decimal.«to_string_digit_count/2»,
      Term.getMapKeys, coef_length_code c, Elixir.Decimal.«normal_digit_count/2»]
    simp (disch := omega) [ite_f]

theorem do_to_string_integer_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (ty : String)
    (hty : ty = "scientific" ∨ ty = "normal") :
    Elixir.Decimal.«do_to_string/2» (newI s c) (.atom ty) = .ok (bin (sgnB s ++ dg c)) := by
  rw [Elixir.Decimal.«do_to_string/2».eq_def]
  have z := zeroes_code 0 (by omega) (by omega)
  rcases hty with rfl | rfl <;> rcases hs with rfl | rfl <;>
  · simp [Term.getMapKeys, integer_to_decimal_binary_nat c, byte_size_bin, sgnB, z]
    apply iolist_bin
    simp [Term.list, iodata_cons_int, iodata_nil, iodata_bin, iodata_cons_bin, iodata_cons_cons, mk_append]

theorem to_string_integer_code (s : Int) (hs : s = 1 ∨ s = -1) (c : Nat) (hc : c < 10 ^ 6178) :
    Elixir.Decimal.«to_string/1» (newI s c) = .ok (bin (sgnB s ++ dg c)) ∧
      Elixir.Decimal.«to_string/2» (newI s c) (.atom "normal") = .ok (bin (sgnB s ++ dg c)) := by
  have keys : Term.getMapKeys [.atom "__struct__"] (newI s c) = [.atom "Elixir.Decimal"] := by
    simp [Term.getMapKeys]
  constructor
  · simp [Elixir.Decimal.«to_string/1», Elixir.Decimal.«to_string/2», keys,
      check_integer_code s c "scientific" (Or.inl rfl) hc,
      do_to_string_integer_code s hs c "scientific" (Or.inl rfl)]
  · simp [Elixir.Decimal.«to_string/2», keys, check_integer_code s c "normal" (Or.inr rfl) hc,
      do_to_string_integer_code s hs c "normal" (Or.inr rfl)]

-- Checking the bound of the law against `10 ^ 6178` evaluates that power.
set_option exponentiation.threshold 6178 in
open Elixir.Decimal.StringLawsTest in
theorem to_string_integer (x : Term) (requires : «to_string_integer:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «to_string_integer:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  simp only [«to_string_integer:requires/1», Term.«true», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨h1, h2⟩ := requires
  obtain ⟨i, rfl⟩ := is_integer_spec h1
  simp [Erlang.erlang.«abs/1»] at h2
  have key : ∀ N : Int, (i.natAbs : Int) < N → N = ((10 ^ 6178 : Nat) : Int) → i.natAbs < 10 ^ 6178 := by
    intro N h e; subst e; exact_mod_cast h
  have hi := key _ h2 rfl
  have hs : sgn i = 1 ∨ sgn i = -1 := by unfold sgn; split <;> simp
  obtain ⟨t1, t2⟩ := to_string_integer_code (sgn i) hs i.natAbs hi
  have ht : itb i = sgnB (sgn i) ++ dg i.natAbs := by
    unfold itb sgnB sgn; by_cases h : i < 0 <;> simp [h]
  refine ⟨0, fun depth _ => ?_⟩
  simp only [Lynx.apply_eq, «to_string_integer:ensures/1», Lynx.Except.ok_bind, new_integer, t1, t2,
    integer_to_binary_int, ht, Erlang.erlang.«==/2_self», Term.«true», Lynx.Except.andAlso]

end DecimalLaws
