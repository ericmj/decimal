defmodule Decimal.PrecisionLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @modes [:down, :half_up, :half_even, :ceiling, :floor, :half_down, :up]

  laws "precision" do
    cutoffs()
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.digits/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/finite",
      "shared/pow10",
      "shared/strip",
      "shared/context_any",
      "precision/postlude"
    ]

    law add_precision(x, y, p, mode),
      requires:
        finite?(x) and finite?(y) and is_integer(p) and p > 0 and mode in @modes and
          exact_sum(x, y) != :zero and normal_at?(rounded_to(exact_sum(x, y), p, mode)),
      ensures:
        Decimal.Context.with(%Decimal.Context{precision: p, rounding: mode}, fn ->
          Decimal.add(decimal(x), decimal(y))
        end) == decimal(rounded_to(exact_sum(x, y), p, mode)),
      proof: ~LEAN"""
      exact DecimalLaws.add_precision x y p mode requires
      """

    law mult_precision(x, y, p, mode),
      requires:
        finite?(x) and finite?(y) and is_integer(p) and p > 0 and mode in @modes and
          elem(x, 1) != 0 and elem(y, 1) != 0 and normal_at?(rounded_to(product(x, y), p, mode)),
      ensures:
        Decimal.Context.with(%Decimal.Context{precision: p, rounding: mode}, fn ->
          Decimal.mult(decimal(x), decimal(y))
        end) == decimal(rounded_to(product(x, y), p, mode)),
      proof: ~LEAN"""
      exact DecimalLaws.mult_precision x y p mode requires
      """

    law div_precision(x, y, p, mode),
      requires:
        finite?(x) and finite?(y) and elem(x, 1) != 0 and elem(y, 1) != 0 and is_integer(p) and
          p > 0 and mode in @modes and normal_at?(divided_to(x, y, p, mode)),
      ensures:
        same_value?(
          Decimal.Context.with(%Decimal.Context{precision: p, rounding: mode}, fn ->
            Decimal.div(decimal(x), decimal(y))
          end),
          divided_to(x, y, p, mode),
          p
        ),
      proof: ~LEAN"""
      exact DecimalLaws.div_precision x y p mode requires
      """

    law negate_precision(x, p, mode),
      requires:
        finite?(x) and is_integer(p) and p > 0 and mode in @modes and
          normal_at?(rounded_to(negated(x, mode), p, mode)),
      ensures:
        Decimal.Context.with(%Decimal.Context{precision: p, rounding: mode}, fn ->
          Decimal.negate(decimal(x))
        end) == decimal(rounded_to(negated(x, mode), p, mode)),
      proof: ~LEAN"""
      exact DecimalLaws.negate_precision x p mode requires
      """

    law abs_precision(x, p, mode),
      requires:
        finite?(x) and is_integer(p) and p > 0 and mode in @modes and
          normal_at?(rounded_to(absolute(x), p, mode)),
      ensures:
        Decimal.Context.with(%Decimal.Context{precision: p, rounding: mode}, fn ->
          Decimal.abs(decimal(x))
        end) == decimal(rounded_to(absolute(x), p, mode)),
      proof: ~LEAN"""
      exact DecimalLaws.abs_precision x p mode requires
      """

    law apply_context_precision(x, p, mode),
      requires:
        finite?(x) and is_integer(p) and p > 0 and mode in @modes and
          normal_at?(rounded_to(x, p, mode)),
      ensures:
        Decimal.Context.with(%Decimal.Context{precision: p, rounding: mode}, fn ->
          Decimal.apply_context(decimal(x))
        end) == decimal(rounded_to(x, p, mode)),
      proof: ~LEAN"""
      exact DecimalLaws.apply_context_precision x p mode requires
      """
  end

  # The exact value rounded to `precision` digits with the rounding mode, a
  # carry to 10^precision becoming 10^(precision - 1) at the next exponent.
  def rounded_to({sign, coef, exp}, precision, mode) do
    case digits(coef) - precision do
      drop when drop > 0 ->
        unit = pow10(drop)
        kept = div(coef, unit)
        coef = if increment?(mode, sign, kept, rem(coef, unit), unit), do: kept + 1, else: kept

        if coef == pow10(precision),
          do: {sign, div(coef, 10), exp + drop + 1},
          else: {sign, coef, exp + drop}

      _ ->
        {sign, coef, exp}
    end
  end

  defp increment?(:down, _sign, _kept, _rest, _unit), do: false
  defp increment?(:up, _sign, _kept, rest, _unit), do: rest > 0
  defp increment?(:ceiling, sign, _kept, rest, _unit), do: rest > 0 and sign == 1
  defp increment?(:floor, sign, _kept, rest, _unit), do: rest > 0 and sign == -1
  defp increment?(:half_up, _sign, _kept, rest, unit), do: 2 * rest >= unit
  defp increment?(:half_down, _sign, _kept, rest, unit), do: 2 * rest > unit

  defp increment?(:half_even, _sign, kept, rest, unit),
    do: 2 * rest > unit or (2 * rest == unit and rem(kept, 2) == 1)

  # The adjusted exponent is within emin and emax of the default context, so
  # the result is neither subnormal nor overflows.
  def normal_at?({_sign, coef, exp}),
    do: exp + digits(coef) - 1 >= -6143 and exp + digits(coef) - 1 <= 6144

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

  def product({sign1, coef1, exp1}, {sign2, coef2, exp2}),
    do: {sign1 * sign2, coef1 * coef2, exp1 + exp2}

  # x / y rounded to `precision` digits with the rounding mode: the integer
  # quotient scaled to at least precision + 1 digits, with the discarded
  # digits and the remainder deciding the increment.
  def divided_to({sign1, coef1, exp1}, {sign2, coef2, exp2}, precision, mode) do
    sign = sign1 * sign2
    scale = max(0, precision + digits(coef2) - digits(coef1) + 2)
    quotient = div(coef1 * pow10(scale), coef2)
    remainder = rem(coef1 * pow10(scale), coef2)
    drop = digits(quotient) - precision
    unit = pow10(drop)
    kept = div(quotient, unit)
    discarded = rem(quotient, unit) * coef2 + remainder

    coef =
      if divided_increment?(mode, sign, kept, discarded, unit * coef2), do: kept + 1, else: kept

    exp = exp1 - exp2 - scale + drop

    if coef == pow10(precision),
      do: {sign, div(coef, 10), exp + 1},
      else: {sign, coef, exp}
  end

  # Whether to round up, given the discarded part as a fraction of the unit.
  defp divided_increment?(:down, _sign, _kept, _part, _whole), do: false
  defp divided_increment?(:up, _sign, _kept, part, _whole), do: part > 0
  defp divided_increment?(:ceiling, sign, _kept, part, _whole), do: part > 0 and sign == 1
  defp divided_increment?(:floor, sign, _kept, part, _whole), do: part > 0 and sign == -1
  defp divided_increment?(:half_up, _sign, _kept, part, whole), do: 2 * part >= whole
  defp divided_increment?(:half_down, _sign, _kept, part, whole), do: 2 * part > whole

  defp divided_increment?(:half_even, _sign, kept, part, whole),
    do: 2 * part > whole or (2 * part == whole and rem(kept, 2) == 1)

  # The decimal has the value of the tuple and at most `precision` digits.
  def same_value?(%Decimal{coef: coef} = num, expected, precision),
    do: coef < pow10(precision) and value_compare(num, decimal(expected)) == :eq

  # The spec's minus, 0 - x, under the rounding mode: the sign flips, but a
  # zero is +0, except that 0 - (+0) is -0 under :floor rounding.
  def negated({sign, 0, exp}, :floor), do: {-sign, 0, exp}
  def negated({_sign, 0, exp}, _mode), do: {1, 0, exp}
  def negated({sign, coef, exp}, _mode), do: {-sign, coef, exp}

  def absolute({_sign, coef, exp}), do: {1, coef, exp}
end
