defmodule Decimal.MultLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "mult" do
    cutoffs()
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.digits/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/context4",
      "shared/context1",
      "shared/finite",
      "shared/representable",
      "shared/pow10",
      "shared/rounded",
      "shared/negate",
      "shared/mult",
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

    law mult_rounded(x, y),
      requires:
        finite?(x) and finite?(y) and elem(x, 1) != 0 and elem(y, 1) != 0 and
          normal?(rounded(product(x, y))),
      ensures: Decimal.mult(decimal(x), decimal(y)) == decimal(rounded(product(x, y))),
      proof: ~LEAN"""
      exact DecimalLaws.mult_rounded x y requires
      """

    law mult_associative(x, y, z),
      requires:
        finite?(x) and finite?(y) and finite?(z) and representable?(product(x, y)) and
          representable?(product(y, z)) and representable?(product(product(x, y), z)),
      ensures:
        Decimal.mult(Decimal.mult(decimal(x), decimal(y)), decimal(z)) ==
          Decimal.mult(decimal(x), Decimal.mult(decimal(y), decimal(z))),
      proof: ~LEAN"""
      exact DecimalLaws.mult_associative x y z requires
      """

    law mult_negate(x, y),
      requires:
        finite?(x) and finite?(y) and elem(x, 1) != 0 and elem(y, 1) != 0 and
          normal?(rounded(product(x, y))),
      ensures:
        Decimal.mult(decimal(negated(x)), decimal(y)) ==
          Decimal.negate(Decimal.mult(decimal(x), decimal(y))),
      proof: ~LEAN"""
      exact DecimalLaws.mult_negate x y requires
      """
  end

  def product({sign1, coef1, exp1}, {sign2, coef2, exp2}),
    do: {sign1 * sign2, coef1 * coef2, exp1 + exp2}

  def negated({sign, coef, exp}), do: {-sign, coef, exp}
end
