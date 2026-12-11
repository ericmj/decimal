defmodule Decimal.DivLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "div" do
    cutoffs()
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/finite",
      "shared/representable",
      "shared/pow10",
      "shared/strip",
      "shared/div_round",
      "div/postlude"
    ]

    law div_rounded(x, y),
      requires:
        representable?(x) and representable?(y) and elem(y, 1) != 0 and
          abs(elem(x, 2)) <= 3000 and abs(elem(y, 2)) <= 3000,
      ensures: correctly_divided?(Decimal.div(decimal(x), decimal(y)), decimal(x), decimal(y)),
      proof: ~LEAN"""
      exact DecimalLaws.div_rounded x y requires
      """

    law div_rem_identity(x, y),
      requires:
        representable?(x) and representable?(y) and elem(y, 1) != 0 and
          quotient_fits?(decimal(x), decimal(y)),
      ensures:
        divided_with_remainder?(Decimal.div_rem(decimal(x), decimal(y)), decimal(x), decimal(y)),
      proof: ~LEAN"""
      exact DecimalLaws.div_rem_identity x y requires
      """

    law div_rem_split(x, y),
      requires:
        representable?(x) and representable?(y) and elem(y, 1) != 0 and
          quotient_fits?(decimal(x), decimal(y)),
      ensures:
        Decimal.div_rem(decimal(x), decimal(y)) ==
          {Decimal.div_int(decimal(x), decimal(y)), Decimal.rem(decimal(x), decimal(y))},
      proof: ~LEAN"""
      exact DecimalLaws.div_rem_split x y requires
      """

    law rem_exponent(x, y),
      requires:
        representable?(x) and representable?(y) and elem(y, 1) != 0 and
          quotient_fits?(decimal(x), decimal(y)),
      ensures: Decimal.rem(decimal(x), decimal(y)).exp == min(elem(x, 2), elem(y, 2)),
      proof: ~LEAN"""
      exact DecimalLaws.rem_exponent x y requires
      """

    law div_mult(x, y),
      requires:
        finite?(x) and finite?(y) and elem(y, 1) != 0 and representable?(product(x, y)) and
          abs(elem(product(x, y), 2)) <= 3000 and abs(elem(y, 2)) <= 3000,
      ensures:
        value_compare(Decimal.div(Decimal.mult(decimal(x), decimal(y)), decimal(y)), decimal(x)) ==
          :eq,
      proof: ~LEAN"""
      exact DecimalLaws.div_mult x y requires
      """
  end

  # The quotient is within half a unit in its last place of x / y, and has 34
  # digits unless it is exact.
  def correctly_divided?(%Decimal{coef: coef} = quotient, num, divisor) do
    exp = quotient.exp |> min(num.exp) |> min(divisor.exp) |> min(0)
    divisor_value = signed(divisor, exp)
    error = 2 * abs(signed(quotient, exp) * divisor_value - signed(num, exp) * pow10(-exp))
    unit = pow10(quotient.exp - exp) * abs(divisor_value)

    coef < max_coef() and error <= unit and (error == 0 or coef >= div(max_coef(), 10))
  end

  # The integer quotient of x / y has at most 34 digits.
  def quotient_fits?(num, divisor) do
    exp = min(num.exp, divisor.exp)
    abs(signed(num, exp)) < abs(signed(divisor, exp)) * max_coef()
  end

  # x = q * y + r with an integral q, |r| < |y|, and r zero or of the sign of x.
  def divided_with_remainder?({quotient, remainder}, num, divisor) do
    exp = num.exp |> min(divisor.exp) |> min(quotient.exp) |> min(remainder.exp) |> min(0)

    integral?(quotient) and
      signed(quotient, exp) * signed(divisor, exp) + signed(remainder, exp) * pow10(-exp) ==
        signed(num, exp) * pow10(-exp) and
      abs(signed(remainder, exp)) < abs(signed(divisor, exp)) and
      (remainder.coef == 0 or remainder.sign == num.sign)
  end

  defp integral?(%Decimal{coef: coef, exp: exp}),
    do: coef == 0 or exp >= 0 or rem(coef, pow10(-exp)) == 0

  defp signed(%Decimal{sign: sign, coef: coef, exp: exp}, base),
    do: sign * coef * pow10(exp - base)

  def product({sign1, coef1, exp1}, {sign2, coef2, exp2}),
    do: {sign1 * sign2, coef1 * coef2, exp1 + exp2}
end
