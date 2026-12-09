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
  end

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
