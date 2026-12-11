defmodule Decimal.AddLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "add" do
    cutoffs()
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.digits/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/context4",
      "shared/finite",
      "shared/representable",
      "shared/pow10",
      "shared/rounded",
      "shared/context1",
      "shared/negate",
      "shared/add",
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

    law add_rounded(x, y),
      requires:
        finite?(x) and finite?(y) and exact_sum(x, y) != :zero and
          normal?(rounded(exact_sum(x, y))),
      ensures: Decimal.add(decimal(x), decimal(y)) == decimal(rounded(exact_sum(x, y))),
      proof: ~LEAN"""
      exact DecimalLaws.add_rounded x y requires
      """

    law sub_add(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.sub(decimal(x), decimal(y)) == Decimal.add(decimal(x), decimal(negated(y))),
      proof: ~LEAN"""
      exact DecimalLaws.sub_add x y requires
      """

    law sub_self(x),
      requires: representable?(x),
      ensures: Decimal.sub(decimal(x), decimal(x)) == decimal({1, 0, elem(x, 2)}),
      proof: ~LEAN"""
      exact DecimalLaws.sub_self x requires
      """

    law add_associative(x, y, z),
      requires:
        finite?(x) and finite?(y) and finite?(z) and elem(x, 2) == elem(y, 2) and
          elem(y, 2) == elem(z, 2) and sum(x, y) != :zero and sum(y, z) != :zero and
          representable?(sum(x, y)) and representable?(sum(y, z)) and
          representable?(sum(sum(x, y), z)),
      ensures:
        Decimal.add(Decimal.add(decimal(x), decimal(y)), decimal(z)) ==
          Decimal.add(decimal(x), Decimal.add(decimal(y), decimal(z))),
      proof: ~LEAN"""
      exact DecimalLaws.add_associative x y z requires
      """

    law add_negate(x, y),
      requires:
        finite?(x) and finite?(y) and exact_sum(x, y) != :zero and
          normal?(rounded(exact_sum(x, y))),
      ensures:
        Decimal.add(decimal(negated(x)), decimal(negated(y))) ==
          Decimal.negate(Decimal.add(decimal(x), decimal(y))),
      proof: ~LEAN"""
      exact DecimalLaws.add_negate x y requires
      """

    law sub_anticommutative(x, y),
      requires:
        finite?(x) and finite?(y) and exact_sum(x, negated(y)) != :zero and
          normal?(rounded(exact_sum(x, negated(y)))),
      ensures:
        Decimal.sub(decimal(y), decimal(x)) == Decimal.negate(Decimal.sub(decimal(x), decimal(y))),
      proof: ~LEAN"""
      exact DecimalLaws.sub_anticommutative x y requires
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

  # The exact sum of two decimals at the smaller of their exponents, or
  # `:zero`.
  def exact_sum({sign1, coef1, exp1}, {sign2, coef2, exp2}) do
    exp = min(exp1, exp2)

    case sign1 * coef1 * pow10(exp1 - exp) + sign2 * coef2 * pow10(exp2 - exp) do
      0 -> :zero
      value when value < 0 -> {-1, -value, exp}
      value -> {1, value, exp}
    end
  end

  def negated({sign, coef, exp}), do: {-sign, coef, exp}
end
