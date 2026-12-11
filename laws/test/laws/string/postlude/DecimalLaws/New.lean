module

public import DecimalLaws.Law

@[expose] public section

/-!
`new/1` on a binary parses it with the default limits and returns the decimal when nothing is
left over, so it reads back what `to_string/1` writes. That proves the `new_to_string` law.
-/

open Lynx Lynx.Conversions

namespace DecimalLaws

theorem new_bin (d : Dispatcher) (l : List UInt8) (v : Term)
    (h : Elixir.Decimal.«parse/1» d (bin l) = .ok (.tuple #[v, bin []])) :
    Elixir.Decimal.«new/1» d (bin l) = .ok v := by
  rw [parse_bin] at h
  have keys : ∀ ks, Term.getMapKeys ks (bin l) = [] := fun _ => rfl
  simp only [Elixir.Decimal.«new/1», keys]
  unfold bin at h ⊢
  unfold limits at h
  simp [Elixir.Decimal.«new/2», Elixir.Decimal.«parse/2», Elixir.Decimal.«parse_limits!/1», h,
    Erlang.erlang.«is_binary/1»]

open Elixir.Decimal.StringLawsTest in
theorem new_to_string (x : Term) (requires : «new_to_string:requires/1» x = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «new_to_string:ensures/1» Erlang.program.fun_table depth x = .ok Term.true := by
  obtain ⟨s, c, e, rfl, hs, hc, he⟩ := req_facts x requires
  refine ⟨0, fun depth _ => ?_⟩
  obtain ⟨b, r, hbr, hb⟩ := body_cons c e
  have hp := parse_body (Dispatcher.ofTable Erlang.program.fun_table depth) c e hc he
  rw [hbr] at hp
  have hq := parse_signed _ s hs c e b r hb hp
  rw [← hbr] at hq
  simp only [Lynx.apply_eq, «new_to_string:ensures/1», decimal_tuple, Lynx.Except.ok_bind,
    to_string_code s hs c e hc he, new_bin _ _ _ hq]
  exact Erlang.erlang.«==/2_self» _

end DecimalLaws
