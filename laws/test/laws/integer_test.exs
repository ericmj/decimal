defmodule Decimal.IntegerLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "integer" do
    cutoffs()
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.trailing_zeros_at_least?/2, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/finite",
      "shared/pow10",
      "shared/strip",
      "integer/postlude"
    ]

    law to_integer_new(i),
      requires: is_integer(i),
      ensures: Decimal.to_integer(Decimal.new(i)) == i,
      proof: ~LEAN"""
      exact DecimalLaws.to_integer_new i requires
      """

    law integer_value(x),
      requires: finite?(x),
      ensures: Decimal.integer?(decimal(x)) == integral?(x),
      proof: ~LEAN"""
      exact DecimalLaws.integer_value x requires
      """

    law div_int_integers(a, b),
      requires:
        is_integer(a) and is_integer(b) and b != 0 and abs(a) < max_coef() and abs(b) < max_coef(),
      ensures: Decimal.to_integer(Decimal.div_int(Decimal.new(a), Decimal.new(b))) == div(a, b),
      proof: ~LEAN"""
      exact DecimalLaws.div_int_integers a b requires
      """

    law rem_integers(a, b),
      requires:
        is_integer(a) and is_integer(b) and b != 0 and abs(a) < max_coef() and abs(b) < max_coef(),
      ensures: Decimal.to_integer(Decimal.rem(Decimal.new(a), Decimal.new(b))) == rem(a, b),
      proof: ~LEAN"""
      exact DecimalLaws.rem_integers a b requires
      """

    law div_rem_integers(a, b),
      requires:
        is_integer(a) and is_integer(b) and b != 0 and abs(a) < max_coef() and abs(b) < max_coef(),
      ensures:
        Decimal.div_rem(Decimal.new(a), Decimal.new(b)) ==
          {Decimal.div_int(Decimal.new(a), Decimal.new(b)),
           Decimal.rem(Decimal.new(a), Decimal.new(b))},
      proof: ~LEAN"""
      exact DecimalLaws.div_rem_integers a b requires
      """

    law to_integer_value(x),
      requires: finite?(x) and integral?(x),
      ensures: Decimal.to_integer(decimal(x)) == integer_of(x),
      proof: ~LEAN"""
      exact DecimalLaws.to_integer_value x requires
      """
  end

  def integral?({_sign, coef, exp}), do: coef == 0 or exp >= 0 or rem(coef, pow10(-exp)) == 0

  def integer_of({sign, coef, exp}) when exp >= 0, do: sign * coef * pow10(exp)
  def integer_of({sign, coef, exp}), do: sign * div(coef, pow10(-exp))
end
