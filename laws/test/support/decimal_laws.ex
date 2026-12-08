defmodule DecimalLaws do
  @moduledoc false

  # Helpers that state the requires and ensures of the laws, shared by every
  # laws group.

  @max_coef 10_000_000_000_000_000_000_000_000_000_000_000

  # One more than the largest coefficient of decimal128, 10^34.
  defmacro max_coef, do: @max_coef

  # The cutoffs and termination suffixes of the `Decimal` code every group
  # translates, for the test modules that `use Lynx.Case`.
  defmacro cutoffs do
    quote do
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
    end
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

  def digits(coef) when coef < 10, do: 1
  def digits(coef), do: 1 + digits(div(coef, 10))

  # A representable decimal whose adjusted exponent is at least emin, so the
  # default context neither rounds it nor treats it as subnormal.
  def normal?({_sign, coef, exp} = num),
    do: representable?(num) and exp + digits(coef) - 1 >= -6143

  def normal?(_), do: false

  # The exact value rounded to 34 digits with :half_up, as the default
  # context rounds a result that is neither subnormal nor overflows.
  def rounded({sign, coef, exp}) do
    case digits(coef) - 34 do
      drop when drop > 0 ->
        unit = pow10(drop)
        coef = div(coef, unit) + if(2 * rem(coef, unit) >= unit, do: 1, else: 0)

        if coef == @max_coef,
          do: {sign, div(@max_coef, 10), exp + drop + 1},
          else: {sign, coef, exp + drop}

      _ ->
        {sign, coef, exp}
    end
  end
end
