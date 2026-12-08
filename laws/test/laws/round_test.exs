defmodule Decimal.RoundLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @modes [:down, :half_up, :half_even, :ceiling, :floor, :half_down, :up]

  @max_coef 10_000_000_000_000_000_000_000_000_000_000_000

  laws "round" do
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
    termination_suffix &Decimal.count_trailing_zeros/3, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.RoundLawsTest.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.RoundLawsTest.digits/1, ~LEAN"partial_fixpoint"

    postlude "round/postlude"

    law round_exponent(x, n, mode),
      requires: roundable?(x, n) and mode in @modes,
      ensures: Decimal.round(decimal(x), n, mode).exp == -n,
      proof: ~LEAN"""
      exact DecimalLaws.round_exponent x n mode requires
      """

    law round_idempotent(x, n, mode),
      requires: roundable?(x, n) and mode in @modes,
      ensures:
        Decimal.round(Decimal.round(decimal(x), n, mode), n, mode) ==
          Decimal.round(decimal(x), n, mode),
      proof: ~LEAN"""
      exact DecimalLaws.round_idempotent x n mode requires
      """

    law round_within_unit(x, n, mode),
      requires: roundable?(x, n) and mode in @modes,
      ensures: within_unit?(Decimal.round(decimal(x), n, mode), decimal(x), n),
      proof: ~LEAN"""
      exact DecimalLaws.round_within_unit x n mode requires
      """

    law round_within_half_unit(x, n, mode),
      requires:
        roundable?(x, n) and mode in @modes and mode in [:half_up, :half_even, :half_down],
      ensures: within_half_unit?(Decimal.round(decimal(x), n, mode), decimal(x), n),
      proof: ~LEAN"""
      exact DecimalLaws.round_within_half_unit x n mode requires
      """

    law round_direction(x, n, mode),
      requires: roundable?(x, n) and mode in @modes,
      ensures: rounded_toward?(Decimal.round(decimal(x), n, mode), decimal(x), mode),
      proof: ~LEAN"""
      exact DecimalLaws.round_direction x n mode requires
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

  # The result of rounding x to n places fits the precision even after a
  # carry, and the target exponent -n is within the default context.
  def roundable?({_sign, coef, exp} = num, n),
    do:
      representable?(num) and is_integer(n) and n >= -6111 and n <= 6176 and
        exp + digits(coef) - 1 + n <= 32

  def roundable?(_num, _n), do: false

  def within_unit?(rounded, num, n) do
    {rounded, num, unit} = aligned(rounded, num, n)
    abs(rounded - num) < unit
  end

  def within_half_unit?(rounded, num, n) do
    {rounded, num, unit} = aligned(rounded, num, n)
    2 * abs(rounded - num) <= unit
  end

  def rounded_toward?(rounded, num, mode) do
    {rounded, num, _unit} = aligned(rounded, num, -rounded.exp)

    case mode do
      :down -> abs(rounded) <= abs(num)
      :up -> abs(rounded) >= abs(num)
      :floor -> rounded <= num
      :ceiling -> rounded >= num
      _ -> true
    end
  end

  # The values of both decimals and of 10^-n as integers at the smaller
  # exponent of the two decimals.
  defp aligned(%Decimal{exp: exp1} = num1, %Decimal{exp: exp2} = num2, n) do
    exp = min(exp1, exp2)
    {signed(num1, exp), signed(num2, exp), pow10(-n - exp)}
  end

  defp signed(%Decimal{sign: sign, coef: coef, exp: exp}, base),
    do: sign * coef * pow10(exp - base)

  def digits(coef) when coef < 10, do: 1
  def digits(coef), do: 1 + digits(div(coef, 10))

  def pow10(0), do: 1
  def pow10(n) when n > 0, do: 10 * pow10(n - 1)
end
