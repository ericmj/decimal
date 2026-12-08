module

public import DecimalLaws.Finite
public import DecimalLaws.Pure
public import Elixir.Decimal.IntegerLawsTest

@[expose] public section

open Lynx

/-!
`Decimal.scale/1` on finite decimals is `max(0, -exp)`, what the law computes
from the tuple's exponent.
-/

namespace DecimalLaws

open Elixir.Decimal.IntegerLawsTest in
theorem scale_value (x : Term) (requires : «scale_value:requires/1» x = .ok Term.true) :
    «scale_value:ensures/1» x = .ok Term.true := by
  obtain ⟨s, c, e, -, rfl⟩ := finite_spec requires
  rw [«scale_value:ensures/1»]
  simp only [decimal_tuple, Lynx.Except.ok_bind, Elixir.Decimal.«scale/1»]
  dl_maps
  have h3 : Erlang.erlang.«element/2» (.integer 3) (.tuple #[.integer s, .integer c, .integer e]) =
      .ok (.integer e) := by simp [Erlang.erlang.«element/2»]
  simp only [h3, Erlang.erlang.«-/1_integer», max_int, Lynx.Except.ok_bind, Erlang.erlang.«==/2_self»]

end DecimalLaws
