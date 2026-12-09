defmodule Decimal.RangeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @emax 6144
  @emin -6143
  # emin - precision + 1, the smallest exponent of a subnormal result.
  @etiny -6176

  laws "range" do
    cutoffs()
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.digits/1, ~LEAN"partial_fixpoint"
    termination_suffix &:lists.mergel/2, ~LEAN"partial_fixpoint", recur: true

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/finite",
      "shared/pow10",
      "shared/context_any",
      "range/postlude"
    ]

    law add_in_context(x, y),
      requires: finite?(x) and finite?(y),
      ensures: in_context(fn -> Decimal.add(decimal(x), decimal(y)) end) == add_expected(x, y),
      proof: ~LEAN"""
      exact DecimalLaws.add_in_context x y requires
      """

    law mult_in_context(x, y),
      requires: finite?(x) and finite?(y),
      ensures: in_context(fn -> Decimal.mult(decimal(x), decimal(y)) end) == mult_expected(x, y),
      proof: ~LEAN"""
      exact DecimalLaws.mult_in_context x y requires
      """

    law add_in_any_context(x, y, ctx),
      requires: finite?(x) and finite?(y) and context?(ctx),
      ensures:
        in_any_context(ctx, fn -> Decimal.add(decimal(x), decimal(y)) end) ==
          add_expected_in(x, y, ctx),
      proof: ~LEAN"""
      exact DecimalLaws.add_in_any_context x y ctx requires
      """

    law mult_in_any_context(x, y, ctx),
      requires: finite?(x) and finite?(y) and context?(ctx),
      ensures:
        in_any_context(ctx, fn -> Decimal.mult(decimal(x), decimal(y)) end) ==
          mult_expected_in(x, y, ctx),
      proof: ~LEAN"""
      exact DecimalLaws.mult_in_any_context x y ctx requires
      """
  end

  @modes [:down, :half_up, :half_even, :ceiling, :floor, :half_down, :up]

  # A context `{precision, rounding, emax, emin}` with finite exponent limits.
  def context?({precision, rounding, emax, emin}),
    do:
      is_integer(precision) and precision >= 1 and rounding in @modes and is_integer(emax) and
        emax >= 0 and is_integer(emin) and emin <= 0

  def context?(_ctx), do: false

  # The result of the function in the context, with no traps, and the flags
  # it leaves, sorted.
  def in_any_context({precision, rounding, emax, emin}, fun) do
    context = %Decimal.Context{
      precision: precision,
      rounding: rounding,
      emax: emax,
      emin: emin,
      traps: []
    }

    Decimal.Context.with(context, fn ->
      result = fun.()
      {result, :lists.sort(Decimal.Context.get().flags)}
    end)
  end

  # The exact sum. A zero sum is negative when both operands are, or, rounding
  # :floor, when their signs differ.
  def add_expected_in({sign1, coef1, exp1}, {sign2, coef2, exp2}, {_, rounding, _, _} = ctx) do
    exp = min(exp1, exp2)

    case sign1 * coef1 * pow10(exp1 - exp) + sign2 * coef2 * pow10(exp2 - exp) do
      0 ->
        sign =
          if (sign1 == -1 and sign2 == -1) or (sign1 != sign2 and rounding == :floor),
            do: -1,
            else: 1

        fit_in({sign, 0, exp}, ctx)

      value when value < 0 ->
        fit_in({-1, -value, exp}, ctx)

      value ->
        fit_in({1, value, exp}, ctx)
    end
  end

  def mult_expected_in({sign1, coef1, exp1}, {sign2, coef2, exp2}, ctx),
    do: fit_in({sign1 * sign2, coef1 * coef2, exp1 + exp2}, ctx)

  # `fit/1` in the context `{precision, rounding, emax, emin}`. Above emax a
  # value overflows to Infinity, or to the largest finite value when the
  # rounding never rounds away from zero in its direction.
  def fit_in({sign, 0, exp}, {precision, _rounding, emax, emin}) do
    etiny = emin - precision + 1

    cond do
      exp > emax -> {%Decimal{sign: sign, coef: 0, exp: emax}, [:clamped]}
      exp < etiny -> {%Decimal{sign: sign, coef: 0, exp: etiny}, [:clamped]}
      true -> {%Decimal{sign: sign, coef: 0, exp: exp}, []}
    end
  end

  def fit_in({sign, coef, exp}, {precision, rounding, emax, emin}) do
    if exp + digits(coef) - 1 < emin do
      drop = max(emin - precision + 1 - exp, 0)
      kept = round_off_in(sign, coef, drop, rounding)

      flags =
        cond do
          kept == 0 -> [:clamped, :inexact, :rounded, :subnormal, :underflow]
          inexact?(coef, drop) -> [:inexact, :rounded, :subnormal, :underflow]
          drop > 0 -> [:rounded, :subnormal]
          true -> [:subnormal]
        end

      {%Decimal{sign: sign, coef: kept, exp: exp + drop}, flags}
    else
      drop = max(digits(coef) - precision, 0)
      kept = round_off_in(sign, coef, drop, rounding)

      {kept, exp} =
        if kept == pow10(precision),
          do: {pow10(precision - 1), exp + drop + 1},
          else: {kept, exp + drop}

      flags =
        cond do
          inexact?(coef, drop) -> [:inexact, :rounded]
          drop > 0 -> [:rounded]
          true -> []
        end

      cond do
        exp + digits(kept) - 1 <= emax ->
          {%Decimal{sign: sign, coef: kept, exp: exp}, flags}

        overflow_to_infinity?(rounding, sign) ->
          {%Decimal{sign: sign, coef: :inf}, [:inexact, :overflow, :rounded]}

        true ->
          largest = %Decimal{sign: sign, coef: pow10(precision) - 1, exp: emax - precision + 1}
          {largest, [:inexact, :overflow, :rounded]}
      end
    end
  end

  def overflow_to_infinity?(:down, _sign), do: false
  def overflow_to_infinity?(:floor, sign), do: sign == -1
  def overflow_to_infinity?(:ceiling, sign), do: sign == 1
  def overflow_to_infinity?(_rounding, _sign), do: true

  # The coefficient with its last `drop` digits rounded off in the rounding mode.
  def round_off_in(_sign, coef, 0, _rounding), do: coef

  def round_off_in(sign, coef, drop, rounding) do
    unit = pow10(drop)
    kept = div(coef, unit)
    rest = rem(coef, unit)

    if rest != 0 and increment?(rounding, sign, kept, compare_half(rest, unit)),
      do: kept + 1,
      else: kept
  end

  def compare_half(rest, unit) when 2 * rest < unit, do: :lt
  def compare_half(rest, unit) when 2 * rest > unit, do: :gt
  def compare_half(_rest, _unit), do: :eq

  # Whether rounding off a nonzero remainder increments the kept digits.
  def increment?(:down, _sign, _kept, _half), do: false
  def increment?(:up, _sign, _kept, _half), do: true
  def increment?(:ceiling, sign, _kept, _half), do: sign == 1
  def increment?(:floor, sign, _kept, _half), do: sign == -1
  def increment?(:half_up, _sign, _kept, half), do: half != :lt
  def increment?(:half_down, _sign, _kept, half), do: half == :gt

  def increment?(:half_even, _sign, kept, half),
    do: half == :gt or (half == :eq and rem(kept, 2) == 1)

  # The result of the function in the default context, and the flags it
  # leaves, sorted.
  def in_context(fun) do
    Decimal.Context.with(%Decimal.Context{}, fn ->
      result = fun.()
      {result, :lists.sort(Decimal.Context.get().flags)}
    end)
  end

  # The exact sum; a zero sum is negative only when both operands are, as
  # :half_up rounding gives it.
  def add_expected({sign1, coef1, exp1}, {sign2, coef2, exp2}) do
    exp = min(exp1, exp2)

    case sign1 * coef1 * pow10(exp1 - exp) + sign2 * coef2 * pow10(exp2 - exp) do
      0 -> fit({if(sign1 == -1 and sign2 == -1, do: -1, else: 1), 0, exp})
      value when value < 0 -> fit({-1, -value, exp})
      value -> fit({1, value, exp})
    end
  end

  def mult_expected({sign1, coef1, exp1}, {sign2, coef2, exp2}),
    do: fit({sign1 * sign2, coef1 * coef2, exp1 + exp2})

  # The General Decimal Arithmetic result of an exact decimal in the default
  # context (precision 34, :half_up, emax 6144, emin -6143), with its sorted
  # flags. A zero only has its exponent held between etiny and emax. A value
  # whose adjusted exponent is below emin is rounded at etiny. Any other value
  # is rounded to 34 digits and overflows to Infinity above emax.
  def fit({sign, 0, exp}) do
    cond do
      exp > @emax -> {%Decimal{sign: sign, coef: 0, exp: @emax}, [:clamped]}
      exp < @etiny -> {%Decimal{sign: sign, coef: 0, exp: @etiny}, [:clamped]}
      true -> {%Decimal{sign: sign, coef: 0, exp: exp}, []}
    end
  end

  def fit({sign, coef, exp} = num) do
    if exp + digits(coef) - 1 < @emin do
      drop = max(@etiny - exp, 0)
      kept = round_off(coef, drop)

      flags =
        cond do
          kept == 0 -> [:clamped, :inexact, :rounded, :subnormal, :underflow]
          inexact?(coef, drop) -> [:inexact, :rounded, :subnormal, :underflow]
          drop > 0 -> [:rounded, :subnormal]
          true -> [:subnormal]
        end

      {%Decimal{sign: sign, coef: kept, exp: exp + drop}, flags}
    else
      {_sign, rounded_coef, rounded_exp} = rounded(num)
      drop = max(digits(coef) - 34, 0)

      flags =
        cond do
          inexact?(coef, drop) -> [:inexact, :rounded]
          drop > 0 -> [:rounded]
          true -> []
        end

      if rounded_exp + digits(rounded_coef) - 1 > @emax,
        do: {%Decimal{sign: sign, coef: :inf}, [:inexact, :overflow, :rounded]},
        else: {%Decimal{sign: sign, coef: rounded_coef, exp: rounded_exp}, flags}
    end
  end

  # The coefficient with its last `drop` digits rounded off :half_up.
  def round_off(coef, 0), do: coef

  def round_off(coef, drop) do
    unit = pow10(drop)
    div(coef, unit) + if(2 * rem(coef, unit) >= unit, do: 1, else: 0)
  end

  # Whether any of the last `drop` digits is nonzero.
  def inexact?(_coef, 0), do: false
  def inexact?(coef, drop), do: rem(coef, pow10(drop)) != 0
end
