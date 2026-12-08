defmodule Decimal.IntegerLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @max_coef 10_000_000_000_000_000_000_000_000_000_000_000

  laws "integer" do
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
    termination_suffix &Decimal.trailing_zeros_at_least?/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.integer_decimal_digit_count/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.count_trailing_zeros/3, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.IntegerLawsTest.pow10/1, ~LEAN"partial_fixpoint"

    postlude "integer/postlude"

    law to_integer_new(i),
      requires: is_integer(i),
      ensures: Decimal.to_integer(Decimal.new(i)) == i,
      proof: ~LEAN"""
      exact DecimalLaws.to_integer_new i requires
      """

    law integer_value(x),
      requires: finite?(x),
      ensures: Decimal.integer?(decimal(x)) == integral?(x),
      proof: ~LEAN"""
      exact DecimalLaws.integer_value x requires
      """

    law div_int_integers(a, b),
      requires:
        is_integer(a) and is_integer(b) and b != 0 and abs(a) < @max_coef and abs(b) < @max_coef,
      ensures: Decimal.to_integer(Decimal.div_int(Decimal.new(a), Decimal.new(b))) == div(a, b),
      proof: ~LEAN"""
      exact DecimalLaws.div_int_integers a b requires
      """

    law rem_integers(a, b),
      requires:
        is_integer(a) and is_integer(b) and b != 0 and abs(a) < @max_coef and abs(b) < @max_coef,
      ensures: Decimal.to_integer(Decimal.rem(Decimal.new(a), Decimal.new(b))) == rem(a, b),
      proof: ~LEAN"""
      exact DecimalLaws.rem_integers a b requires
      """

    law div_rem_integers(a, b),
      requires:
        is_integer(a) and is_integer(b) and b != 0 and abs(a) < @max_coef and abs(b) < @max_coef,
      ensures:
        Decimal.div_rem(Decimal.new(a), Decimal.new(b)) ==
          {Decimal.div_int(Decimal.new(a), Decimal.new(b)),
           Decimal.rem(Decimal.new(a), Decimal.new(b))},
      proof: ~LEAN"""
      exact DecimalLaws.div_rem_integers a b requires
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

  def integral?({_sign, coef, exp}), do: coef == 0 or exp >= 0 or rem(coef, pow10(-exp)) == 0

  def pow10(0), do: 1
  def pow10(n) when n > 0, do: 10 * pow10(n - 1)
end
