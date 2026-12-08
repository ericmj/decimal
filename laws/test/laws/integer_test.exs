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
      "shared/context4",
      "shared/context1",
      "shared/finite",
      "shared/pow10",
      "shared/strip",
      "shared/add",
      "shared/mult",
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

    law compare_integers(a, b),
      requires: is_integer(a) and is_integer(b),
      ensures: Decimal.compare(a, b) == integer_order(a, b),
      proof: ~LEAN"""
      exact DecimalLaws.compare_integers a b requires
      """

    law add_integers(a, b),
      requires:
        is_integer(a) and is_integer(b) and abs(a) < div(max_coef(), 10) and
          abs(b) < div(max_coef(), 10),
      ensures:
        Decimal.to_integer(Decimal.add(a, b)) == a + b and
          Decimal.to_integer(Decimal.sub(a, b)) == a - b,
      proof: ~LEAN"""
      exact DecimalLaws.add_integers a b requires
      """

    law mult_integers(a, b),
      requires: is_integer(a) and is_integer(b) and abs(a * b) < max_coef(),
      ensures: Decimal.to_integer(Decimal.mult(a, b)) == a * b,
      proof: ~LEAN"""
      exact DecimalLaws.mult_integers a b requires
      """

    law scale_value(x),
      requires: finite?(x),
      ensures: Decimal.scale(decimal(x)) == max(0, -elem(x, 2)),
      proof: ~LEAN"""
      exact DecimalLaws.scale_value x requires
      """
  end

  def integral?({_sign, coef, exp}), do: coef == 0 or exp >= 0 or rem(coef, pow10(-exp)) == 0

  def integer_of({sign, coef, exp}) when exp >= 0, do: sign * coef * pow10(exp)
  def integer_of({sign, coef, exp}), do: sign * div(coef, pow10(-exp))

  def integer_order(a, b) when a < b, do: :lt
  def integer_order(a, b) when a > b, do: :gt
  def integer_order(_a, _b), do: :eq
end
