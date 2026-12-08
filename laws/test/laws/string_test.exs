defmodule Decimal.StringLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @max_coef 10_000_000_000_000_000_000_000_000_000_000_000

  laws "string" do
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
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.integer_decimal_digit_count/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.integer_to_decimal_iodata/3, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.do_to_string/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.count_trailing_zeros/3, ~LEAN"partial_fixpoint"

    postlude "string/postlude"

    law parse_to_string(x),
      requires: finite?(x) and elem(x, 1) < @max_coef and abs(elem(x, 2)) <= 6144,
      ensures: Decimal.parse(Decimal.to_string(decimal(x))) == {decimal(x), ""},
      proof: ~LEAN"""
      exact DecimalLaws.parse_to_string x requires
      """

    law parse_to_string_raw(x),
      requires: finite?(x) and elem(x, 1) < @max_coef and abs(elem(x, 2)) <= 6144,
      ensures: Decimal.parse(Decimal.to_string(decimal(x), :raw)) == {decimal(x), ""},
      proof: ~LEAN"""
      exact DecimalLaws.parse_to_string_raw x requires
      """

    law parse_to_string_normal(x),
      requires: finite?(x) and elem(x, 1) < @max_coef and elem(x, 2) <= 0 and elem(x, 2) >= -6144,
      ensures: Decimal.parse(Decimal.to_string(decimal(x), :normal)) == {decimal(x), ""},
      proof: ~LEAN"""
      exact DecimalLaws.parse_to_string_normal x requires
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
end
