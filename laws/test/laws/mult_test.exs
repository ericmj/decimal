defmodule Decimal.MultLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "mult" do
    cutoffs()

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/context4",
      "shared/context1",
      "shared/finite",
      "shared/representable",
      "mult/postlude"
    ]

    law mult_commutative(x, y),
      requires: finite?(x) and finite?(y),
      ensures: Decimal.mult(decimal(x), decimal(y)) == Decimal.mult(decimal(y), decimal(x)),
      proof: ~LEAN"""
      exact DecimalLaws.mult_commutative x y requires
      """

    law mult_exact(x, y),
      requires: finite?(x) and finite?(y) and representable?(product(x, y)),
      ensures: Decimal.mult(decimal(x), decimal(y)) == decimal(product(x, y)),
      proof: ~LEAN"""
      exact DecimalLaws.mult_exact x y requires
      """
  end

  def product({sign1, coef1, exp1}, {sign2, coef2, exp2}),
    do: {sign1 * sign2, coef1 * coef2, exp1 + exp2}
end
