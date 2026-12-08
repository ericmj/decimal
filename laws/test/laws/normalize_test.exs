defmodule Decimal.NormalizeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @max_coef 10_000_000_000_000_000_000_000_000_000_000_000

  laws "normalize" do
    # Laws build every decimal from its fields, so these error paths and the
    # parsing of infinities and NaN are never reached. `String.downcase/1`
    # goes through `String.Unicode`, whose translation doesn't verify, and
    # Lean has no model of `:binary.at/2`.
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff &String.Chars.to_string/1
    cutoff &ArgumentError.exception/1
    cutoff &String.downcase/1
    cutoff &:binary.at/2
    cutoff_impls Enumerable, except: [List]
    # Lean can't show that these recursions terminate.
    termination_suffix &Decimal.pow10/1, ~LEAN"partial_fixpoint", chunk_clauses: 8
    termination_suffix &Decimal.count_trailing_zeros/3, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.integer_decimal_digit_count/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.NormalizeLawsTest.pow10/1, ~LEAN"partial_fixpoint"

    prelude "normalize/prelude"
    postlude "normalize/postlude"

    law normalize_value(x),
      requires: representable?(x),
      ensures: value_compare(Decimal.normalize(decimal(x)), decimal(x)) == :eq,
      proof: ~LEAN"""
      exact DecimalLaws.normalize_value x requires
      """

    law normalize_canonical(x),
      requires: representable?(x),
      ensures: canonical?(Decimal.normalize(decimal(x)), elem(x, 0)),
      proof: ~LEAN"""
      exact DecimalLaws.normalize_canonical x requires
      """

    law normalize_idempotent(x),
      requires: representable?(x),
      ensures: Decimal.normalize(Decimal.normalize(decimal(x))) == Decimal.normalize(decimal(x)),
      proof: ~LEAN"""
      exact DecimalLaws.normalize_idempotent x requires
      """

    law negate_representable(x),
      requires: representable?(x),
      ensures: Decimal.negate(decimal(x)) == decimal(negated(x)),
      proof: ~LEAN"""
      exact DecimalLaws.negate_representable x requires
      """

    law abs_representable(x),
      requires: representable?(x),
      ensures: Decimal.abs(decimal(x)) == decimal(absolute(x)),
      proof: ~LEAN"""
      exact DecimalLaws.abs_representable x requires
      """
  end

  def finite?({sign, coef, exp}),
    do: sign in [1, -1] and is_integer(coef) and coef >= 0 and is_integer(exp)

  def finite?(_), do: false

  # Every finite decimal128 value: a coefficient of at most 34 digits and an
  # exponent between etiny and emax - precision + 1 of the default context.
  def representable?({_sign, coef, exp} = num),
    do: finite?(num) and coef < @max_coef and exp >= -6176 and exp <= 6111

  def representable?(_), do: false

  def decimal({sign, coef, exp}), do: %Decimal{sign: sign, coef: coef, exp: exp}

  # The order of the exact values of two finite decimals, aligned at the
  # smaller exponent.
  def value_compare(%Decimal{sign: sign1, coef: coef1, exp: exp1}, %Decimal{
        sign: sign2,
        coef: coef2,
        exp: exp2
      }) do
    exp = min(exp1, exp2)
    integer_compare(sign1 * coef1 * pow10(exp1 - exp), sign2 * coef2 * pow10(exp2 - exp))
  end

  defp integer_compare(left, right) when left < right, do: :lt
  defp integer_compare(left, right) when left > right, do: :gt
  defp integer_compare(_left, _right), do: :eq

  def pow10(0), do: 1
  def pow10(n) when n > 0, do: 10 * pow10(n - 1)

  # Zero has exponent 0 and any other coefficient has no trailing zero.
  def canonical?(%Decimal{sign: sign, coef: coef, exp: exp}, sign),
    do: (coef == 0 and exp == 0) or (is_integer(coef) and rem(coef, 10) != 0)

  def canonical?(_num, _sign), do: false
  def negated({sign, coef, exp}), do: {-sign, coef, exp}

  def absolute({_sign, coef, exp}), do: {1, coef, exp}
end
