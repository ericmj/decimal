defmodule Decimal.CompareLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @max_coef 10_000_000_000_000_000_000_000_000_000_000_000

  laws "compare" do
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
    termination_suffix &Decimal.integer_decimal_digit_count/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.count_trailing_zeros/3, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.CompareLawsTest.pow10/1, ~LEAN"partial_fixpoint"

    prelude "compare/prelude"
    postlude "compare/postlude"

    law compare_value(x, y),
      requires: finite?(x) and finite?(y),
      ensures: Decimal.compare(decimal(x), decimal(y)) == value_compare(decimal(x), decimal(y)),
      proof: ~LEAN"""
      exact DecimalLaws.compare_value x y requires
      """

    law equal_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.equal?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) == :eq),
      proof: ~LEAN"""
      exact DecimalLaws.equal_compare x y requires
      """

    law lt_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.lt?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) == :lt),
      proof: ~LEAN"""
      exact DecimalLaws.lt_compare x y requires
      """

    law gt_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.gt?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) == :gt),
      proof: ~LEAN"""
      exact DecimalLaws.gt_compare x y requires
      """

    law lte_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.lte?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) != :gt),
      proof: ~LEAN"""
      exact DecimalLaws.lte_compare x y requires
      """

    law gte_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.gte?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) != :lt),
      proof: ~LEAN"""
      exact DecimalLaws.gte_compare x y requires
      """

    law compare_antisymmetric(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.compare(decimal(x), decimal(y)) ==
          opposite(Decimal.compare(decimal(y), decimal(x))),
      proof: ~LEAN"""
      exact DecimalLaws.compare_antisymmetric x y requires
      """

    law compare_transitive(x, y, z),
      requires: finite?(x) and finite?(y) and finite?(z),
      ensures:
        not (Decimal.compare(decimal(x), decimal(y)) != :gt and
               Decimal.compare(decimal(y), decimal(z)) != :gt) or
          Decimal.compare(decimal(x), decimal(z)) != :gt,
      proof: ~LEAN"""
      exact DecimalLaws.compare_transitive x y z requires
      """

    law max_value(x, y),
      requires: representable?(x) and representable?(y),
      ensures:
        Decimal.max(decimal(x), decimal(y)) in [decimal(x), decimal(y)] and
          value_compare(Decimal.max(decimal(x), decimal(y)), decimal(x)) != :lt and
          value_compare(Decimal.max(decimal(x), decimal(y)), decimal(y)) != :lt,
      proof: ~LEAN"""
      exact DecimalLaws.max_value x y requires
      """

    law min_value(x, y),
      requires: representable?(x) and representable?(y),
      ensures:
        Decimal.min(decimal(x), decimal(y)) in [decimal(x), decimal(y)] and
          value_compare(Decimal.min(decimal(x), decimal(y)), decimal(x)) != :gt and
          value_compare(Decimal.min(decimal(x), decimal(y)), decimal(y)) != :gt,
      proof: ~LEAN"""
      exact DecimalLaws.min_value x y requires
      """

    law positive_value(x),
      requires: finite?(x),
      ensures:
        Decimal.positive?(decimal(x)) == (value_compare(decimal(x), %Decimal{coef: 0}) == :gt),
      proof: ~LEAN"""
      exact DecimalLaws.positive_value x requires
      """

    law negative_value(x),
      requires: finite?(x),
      ensures:
        Decimal.negative?(decimal(x)) == (value_compare(decimal(x), %Decimal{coef: 0}) == :lt),
      proof: ~LEAN"""
      exact DecimalLaws.negative_value x requires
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
  def opposite(:lt), do: :gt
  def opposite(:eq), do: :eq
  def opposite(:gt), do: :lt
end
