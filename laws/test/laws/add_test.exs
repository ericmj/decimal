defmodule Decimal.AddLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @max_coef 10_000_000_000_000_000_000_000_000_000_000_000

  laws "add" do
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

    postlude "add/postlude"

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

  # The exact sum of two decimals with the same exponent, or `:zero`.
  def sum({sign1, coef1, exp}, {sign2, coef2, exp}) do
    case sign1 * coef1 + sign2 * coef2 do
      0 -> :zero
      value when value < 0 -> {-1, -value, exp}
      value -> {1, value, exp}
    end
  end
end
