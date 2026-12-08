defmodule Decimal.AddLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "add" do
    cutoffs()

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/context4",
      "shared/finite",
      "add/postlude"
    ]

    law add_commutative(x, y),
      requires: finite?(x) and finite?(y),
      ensures: Decimal.add(decimal(x), decimal(y)) == Decimal.add(decimal(y), decimal(x)),
      proof: ~LEAN"""
      exact DecimalLaws.add_commutative x y requires
      """

    law add_exact(x, y),
      requires:
        finite?(x) and finite?(y) and elem(x, 2) == elem(y, 2) and sum(x, y) != :zero and
          representable?(sum(x, y)),
      ensures: Decimal.add(decimal(x), decimal(y)) == decimal(sum(x, y)),
      proof: ~LEAN"""
      exact DecimalLaws.add_exact x y requires
      """
  end

  # The exact sum of two decimals with the same exponent, or `:zero`.
  def sum({sign1, coef1, exp}, {sign2, coef2, exp}) do
    case sign1 * coef1 + sign2 * coef2 do
      0 -> :zero
      value when value < 0 -> {-1, -value, exp}
      value -> {1, value, exp}
    end
  end
end
