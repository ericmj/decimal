defmodule Decimal.AlgebraLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "algebra" do
    cutoffs()

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/context4",
      "shared/context1",
      "shared/finite",
      "shared/representable",
      "shared/add",
      "shared/mult",
      "algebra/postlude"
    ]

    law distributive(x, y, z),
      requires:
        finite?(x) and finite?(y) and finite?(z) and elem(x, 1) != 0 and elem(y, 1) != 0 and
          elem(z, 1) != 0 and elem(y, 2) == elem(z, 2) and sum(y, z) != :zero and
          representable?(sum(y, z)) and representable?(product(x, y)) and
          representable?(product(x, z)) and representable?(product(x, sum(y, z))),
      ensures:
        Decimal.mult(decimal(x), Decimal.add(decimal(y), decimal(z))) ==
          Decimal.add(Decimal.mult(decimal(x), decimal(y)), Decimal.mult(decimal(x), decimal(z))),
      proof: ~LEAN"""
      exact DecimalLaws.distributive x y z requires
      """
  end

  def product({sign1, coef1, exp1}, {sign2, coef2, exp2}),
    do: {sign1 * sign2, coef1 * coef2, exp1 + exp2}

  # The exact sum of two decimals with the same exponent, or `:zero`.
  def sum({sign1, coef1, exp}, {sign2, coef2, exp}) do
    case sign1 * coef1 + sign2 * coef2 do
      0 -> :zero
      value when value < 0 -> {-1, -value, exp}
      value -> {1, value, exp}
    end
  end
end
