defmodule Decimal.SqrtLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @modes [:down, :half_up, :half_even, :ceiling, :floor, :half_down, :up]

  laws "sqrt" do
    cutoffs()
    termination_suffix &Decimal.sqrt_loop/2, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/finite",
      "shared/representable",
      "shared/pow10",
      "shared/context_any",
      "shared/div_round",
      "sqrt/postlude"
    ]

    law sqrt_rounded(x),
      requires: representable?(x) and elem(x, 0) == 1 and elem(x, 1) != 0,
      ensures: correctly_rooted?(Decimal.sqrt(decimal(x)), x),
      proof: ~LEAN"""
      exact DecimalLaws.sqrt_rounded x requires
      """

    law sqrt_precision(x, p, mode),
      requires:
        representable?(x) and elem(x, 0) == 1 and elem(x, 1) != 0 and is_integer(p) and p > 0 and
          mode in @modes,
      ensures:
        rounded_root?(
          Decimal.Context.with(%Decimal.Context{precision: p, rounding: mode}, fn ->
            Decimal.sqrt(decimal(x))
          end),
          x,
          p
        ),
      proof: ~LEAN"""
      exact DecimalLaws.sqrt_precision x p mode requires
      """

    law sqrt_rounding(x, p, emax, mode),
      requires:
        representable?(x) and elem(x, 0) == 1 and elem(x, 1) != 0 and is_integer(p) and p > 0 and
          is_integer(emax) and emax >= -6143 and mode in @modes,
      ensures:
        Decimal.Context.with(%Decimal.Context{precision: p, emax: emax, rounding: mode}, fn ->
          Decimal.sqrt(decimal(x))
        end) ==
          Decimal.Context.with(
            %Decimal.Context{precision: p, emax: emax, rounding: :half_even},
            fn ->
              Decimal.sqrt(decimal(x))
            end
          ),
      proof: ~LEAN"""
      exact DecimalLaws.sqrt_rounding x p emax mode requires
      """

    law sqrt_square(r, f),
      requires: is_integer(r) and r > 0 and representable?({1, r * r, 2 * f}),
      ensures: Decimal.sqrt(decimal({1, r * r, 2 * f})) == decimal({1, r, f}),
      proof: ~LEAN"""
      exact DecimalLaws.sqrt_square r f requires
      """

    law sqrt_zero(s, e),
      requires: s in [1, -1] and representable?({s, 0, e}),
      ensures:
        flags_after(fn -> Decimal.sqrt(decimal({s, 0, e})) end) ==
          {decimal({s, 0, Integer.floor_div(e, 2)}), []},
      proof: ~LEAN"""
      exact DecimalLaws.sqrt_zero s e requires
      """

    law sqrt_infinity(),
      ensures: flags_after(fn -> Decimal.sqrt(infinity(1)) end) == {infinity(1), []},
      proof: ~LEAN"""
      exact DecimalLaws.sqrt_infinity
      """

    law sqrt_flags(x),
      requires: representable?(x) and elem(x, 0) == 1 and elem(x, 1) != 0,
      ensures: exact_flags?(flags_after(fn -> Decimal.sqrt(decimal(x)) end), x),
      proof: ~LEAN"""
      exact DecimalLaws.sqrt_flags x requires
      """

    law trapped_sqrt_negative(x),
      requires: finite?(x) and elem(x, 0) == -1 and elem(x, 1) != 0,
      ensures:
        trapped(fn -> Decimal.sqrt(decimal(x)) end) ==
          {:invalid_operation, "less than zero", [:invalid_operation]} and
          trapped(fn -> Decimal.sqrt(infinity(-1)) end) ==
            {:invalid_operation, "less than zero", [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.trapped_sqrt_negative x requires
      """

    law untrapped_sqrt_negative(x),
      requires: finite?(x) and elem(x, 0) == -1 and elem(x, 1) != 0,
      ensures:
        untrapped(fn -> Decimal.sqrt(decimal(x)) end) == {nan(1), [:invalid_operation]} and
          untrapped(fn -> Decimal.sqrt(infinity(-1)) end) == {nan(1), [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.untrapped_sqrt_negative x requires
      """

    law sqrt_nan(s),
      requires: s in [1, -1],
      ensures: flags_after(fn -> Decimal.sqrt(nan(s)) end) == {nan(s), []},
      proof: ~LEAN"""
      exact DecimalLaws.sqrt_nan s requires
      """
  end

  def nan(sign), do: %Decimal{sign: sign, coef: :NaN}
  def infinity(sign), do: %Decimal{sign: sign, coef: :inf}

  # The root is within half a unit in its last place of the exact root of x,
  # has 34 digits unless it is exact, and has the exponent floor(e / 2) when it
  # is exact. Both sides are squared, at the smaller of the exponents of x and
  # of the square of the root.
  def correctly_rooted?(%Decimal{sign: 1, coef: coef, exp: exp}, {1, c, e})
      when is_integer(coef) do
    base = min(e, 2 * exp)
    value = 4 * c * pow10(e - base)
    scale = pow10(2 * exp - base)

    coef < max_coef() and (2 * coef - 1) * (2 * coef - 1) * scale <= value and
      value < (2 * coef + 1) * (2 * coef + 1) * scale and
      if(4 * coef * coef * scale == value,
        do: exp == Integer.floor_div(e, 2),
        else: coef >= div(max_coef(), 10)
      )
  end

  def correctly_rooted?(_root, _x), do: false

  # The root is the square root of x rounded half even to `precision` digits:
  # an exact root of at most `precision` digits, or a coefficient n of
  # `precision` digits whose unit has the exact root within half a unit of n,
  # a tie going to an even n. Below 10^(precision - 1), the least such n, the
  # largest coefficient of the next lower unit rounds up to it, so the root
  # may be below that n by half of that lower unit. Both sides are squared and
  # scaled by 400, at the smaller of the exponents of x and of the square of
  # the unit.
  def rounded_root?(%Decimal{sign: 1, coef: coef, exp: exp}, {1, c, e}, precision)
      when is_integer(coef) and coef > 0 do
    base = min(e, 2 * exp)
    value = 400 * c * pow10(e - base)
    scale = pow10(2 * exp - base)
    least = pow10(precision - 1)
    low = if coef == least, do: 20 * coef - 1, else: 20 * coef - 10
    high = 20 * coef + 10

    coef < pow10(precision) and
      (400 * coef * coef * scale == value or
         (coef >= least and
            (low * low * scale < value or
               (low * low * scale == value and (coef == least or rem(coef, 2) == 0))) and
            (value < high * high * scale or (value == high * high * scale and rem(coef, 2) == 0))))
  end

  def rounded_root?(_root, _x, _precision), do: false

  # No flags when the root squares to x, and `:inexact` and `:rounded`
  # otherwise.
  def exact_flags?({%Decimal{sign: 1, coef: coef, exp: exp}, flags}, {1, c, e})
      when is_integer(coef) do
    base = min(e, 2 * exp)
    exact = coef * coef * pow10(2 * exp - base) == c * pow10(e - base)
    flags == if(exact, do: [], else: [:inexact, :rounded])
  end

  def exact_flags?(_result, _x), do: false

  # The result of the function in the default context, and the flags it
  # leaves, sorted.
  def flags_after(fun) do
    Decimal.Context.with(%Decimal.Context{}, fn ->
      result = fun.()
      {result, :lists.sort(Decimal.Context.get().flags)}
    end)
  end

  # The result of the function with no trap enabled, and the context flags it
  # leaves, sorted.
  def untrapped(fun) do
    Decimal.Context.with(%Decimal.Context{traps: []}, fn ->
      result = fun.()
      {result, :lists.sort(Decimal.Context.get().flags)}
    end)
  end

  # The signal and reason of the `Decimal.Error` the function raises in a
  # context with the default traps, and the context flags it leaves, sorted.
  def trapped(fun) do
    Decimal.Context.with(%Decimal.Context{}, fn ->
      try do
        {:ok, fun.()}
      rescue
        error in Decimal.Error ->
          {error.signal, error.reason, :lists.sort(Decimal.Context.get().flags)}
      end
    end)
  end
end
