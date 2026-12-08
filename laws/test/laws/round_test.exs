defmodule Decimal.RoundLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @modes [:down, :half_up, :half_even, :ceiling, :floor, :half_down, :up]

  laws "round" do
    cutoffs()
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.digits/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/strip",
      "shared/finite",
      "shared/representable",
      "shared/pow10",
      "round/postlude"
    ]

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

    law round_ties(x, n, mode),
      requires: roundable?(x, n) and mode in [:half_up, :half_down, :half_even],
      ensures: tie_broken?(Decimal.round(decimal(x), n, mode), decimal(x), n, mode),
      proof: ~LEAN"""
      exact DecimalLaws.round_ties x n mode requires
      """

    law round_symmetric(x, n, mode),
      requires: roundable?(x, n) and mode in [:down, :up, :half_up, :half_down, :half_even],
      ensures:
        Decimal.round(decimal(negated(x)), n, mode) == negated(Decimal.round(decimal(x), n, mode)),
      proof: ~LEAN"""
      exact DecimalLaws.round_symmetric x n mode requires
      """

    law round_floor_ceiling(x, n),
      requires: roundable?(x, n),
      ensures:
        Decimal.round(decimal(x), n, :floor) ==
          negated(Decimal.round(decimal(negated(x)), n, :ceiling)),
      proof: ~LEAN"""
      exact DecimalLaws.round_floor_ceiling x n requires
      """
  end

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

  # On an exact tie, :half_up rounds away from zero, :half_down toward zero and
  # :half_even to an even coefficient.
  def tie_broken?(rounded, num, n, mode) do
    {rounded_value, value, unit} = aligned(rounded, num, n)

    2 * abs(rounded_value - value) != unit or
      case mode do
        :half_up -> abs(rounded_value) > abs(value)
        :half_down -> abs(rounded_value) < abs(value)
        :half_even -> rem(rounded.coef, 2) == 0
      end
  end

  def negated({sign, coef, exp}), do: {-sign, coef, exp}
  def negated(%Decimal{sign: sign} = num), do: %{num | sign: -sign}
end
