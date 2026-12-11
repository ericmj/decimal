defmodule Decimal.FloatLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "float" do
    cutoffs()
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.FloatLawsTest.pow2/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/finite",
      "shared/pow10",
      "float/postlude"
    ]

    law to_float_nearest(x),
      requires: finite?(x) and elem(x, 1) != 0 and within_double?(x),
      ensures: nearest?(x, Decimal.to_float(decimal(x))),
      proof: ~LEAN"""
      exact DecimalLaws.to_float_nearest x requires
      """

    law from_float_round_trip(f),
      requires: is_float(f) and normal_float?(f),
      ensures: Decimal.to_float(Decimal.from_float(f)) === f,
      proof: ~LEAN"""
      exact DecimalLaws.from_float_round_trip f requires
      """
  end

  # The bounds `to_float/1` accepts: 2.2250738585072014E-308 and
  # 1.7976931348623158E+308 in magnitude.
  def within_double?({_sign, coef, exp}) do
    value = %Decimal{sign: 1, coef: coef, exp: exp}

    value_compare(value, %Decimal{sign: 1, coef: 22_250_738_585_072_014, exp: -324}) != :lt and
      value_compare(value, %Decimal{sign: 1, coef: 17_976_931_348_623_158, exp: 292}) != :gt
  end

  # A nonzero float with a nonzero biased exponent: neither zero nor subnormal.
  def normal_float?(float) do
    <<_sign::1, exp::11, _fraction::52>> = <<float::float>>
    exp != 0
  end

  # Whether the normal float has the sign of the nonzero decimal and is the
  # binary64 value nearest to it, ties to even. With significand `mant` and
  # exponent `p`, the float is nearest when the decimal lies between the
  # midpoints to its neighbours, (mant - 1/2) * 2^p and (mant + 1/2) * 2^p. The
  # neighbour below a power of two is half as far, so that midpoint is
  # (mant - 1/4) * 2^p.
  def nearest?({sign, coef, exp}, float) when is_float(float) do
    <<float_sign::1, biased::11, fraction::52>> = <<float::float>>

    if float_sign != if(sign == -1, do: 1, else: 0) or biased == 0 do
      false
    else
      mant = fraction + pow2(52)
      p = biased - 1075

      low =
        if fraction == 0 and biased > 1,
          do: compare_scaled(coef, exp, 4 * mant - 1, 4, p),
          else: compare_scaled(coef, exp, 2 * mant - 1, 2, p)

      high = compare_scaled(coef, exp, 2 * mant + 1, 2, p)
      even = rem(mant, 2) == 0

      (low == :gt or (low == :eq and even)) and (high == :lt or (high == :eq and even))
    end
  end

  def nearest?(_x, _float), do: false

  # The order of coef * 10^exp and num / den * 2^p.
  def compare_scaled(coef, exp, num, den, p) do
    left = coef * den * pow10(max(exp, 0)) * pow2(max(-p, 0))
    right = num * pow2(max(p, 0)) * pow10(max(-exp, 0))

    cond do
      left < right -> :lt
      left > right -> :gt
      true -> :eq
    end
  end

  def pow2(0), do: 1
  def pow2(n) when n > 0, do: 2 * pow2(n - 1)
end
