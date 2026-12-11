defmodule Decimal.SignalsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  @modes [:down, :half_up, :half_even, :ceiling, :floor, :half_down, :up]

  laws "signals" do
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
      "shared/representable",
      "shared/strip",
      "shared/context_any",
      "signals/postlude"
    ]

    law invalid_add_infinities(s),
      requires: s in [1, -1],
      ensures:
        untrapped(fn -> Decimal.add(infinity(s), infinity(-s)) end) ==
          {nan(1), [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.invalid_add_infinities s requires
      """

    law division_by_zero(x, e),
      requires: finite?(x) and elem(x, 1) != 0 and is_integer(e),
      ensures:
        untrapped(fn -> Decimal.div(decimal(x), zero(e)) end) ==
          {infinity(elem(x, 0)), [:division_by_zero]},
      proof: ~LEAN"""
      exact DecimalLaws.division_by_zero x e requires
      """

    law div_int_by_zero(x, e),
      requires: finite?(x) and elem(x, 1) != 0 and is_integer(e),
      ensures:
        untrapped(fn -> Decimal.div_int(decimal(x), zero(e)) end) ==
          {infinity(elem(x, 0)), [:division_by_zero]},
      proof: ~LEAN"""
      exact DecimalLaws.div_int_by_zero x e requires
      """

    law invalid_zero_by_zero(e1, e2),
      requires: is_integer(e1) and is_integer(e2),
      ensures:
        untrapped(fn -> Decimal.div(zero(e1), zero(e2)) end) == {nan(1), [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.invalid_zero_by_zero e1 e2 requires
      """

    law invalid_zero_times_infinity(s, e),
      requires: s in [1, -1] and is_integer(e),
      ensures:
        untrapped(fn -> Decimal.mult(zero(e), infinity(s)) end) == {nan(1), [:invalid_operation]} and
          untrapped(fn -> Decimal.mult(infinity(s), zero(e)) end) ==
            {nan(1), [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.invalid_zero_times_infinity s e requires
      """

    law invalid_round_infinity(s, n, mode),
      requires: s in [1, -1] and is_integer(n) and mode in @modes,
      ensures:
        untrapped(fn -> Decimal.round(infinity(s), n, mode) end) == {nan(1), [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.invalid_round_infinity s n mode requires
      """

    law trapped_add_infinities(s),
      requires: s in [1, -1],
      ensures:
        trapped(fn -> Decimal.add(infinity(s), infinity(-s)) end) ==
          {:invalid_operation, "adding +Infinity and -Infinity", [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.trapped_add_infinities s requires
      """

    law trapped_division_by_zero(x, e),
      requires: finite?(x) and elem(x, 1) != 0 and is_integer(e),
      ensures:
        trapped(fn -> Decimal.div(decimal(x), zero(e)) end) ==
          {:division_by_zero, nil, [:division_by_zero]} and
          trapped(fn -> Decimal.div_int(decimal(x), zero(e)) end) ==
            {:division_by_zero, nil, [:division_by_zero]},
      proof: ~LEAN"""
      exact DecimalLaws.trapped_division_by_zero x e requires
      """

    law trapped_zero_by_zero(e1, e2),
      requires: is_integer(e1) and is_integer(e2),
      ensures:
        trapped(fn -> Decimal.div(zero(e1), zero(e2)) end) ==
          {:invalid_operation, "0 / 0", [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.trapped_zero_by_zero e1 e2 requires
      """

    law trapped_zero_times_infinity(s, e),
      requires: s in [1, -1] and is_integer(e),
      ensures:
        trapped(fn -> Decimal.mult(zero(e), infinity(s)) end) ==
          {:invalid_operation, "0 * ±Infinity", [:invalid_operation]} and
          trapped(fn -> Decimal.mult(infinity(s), zero(e)) end) ==
            {:invalid_operation, "0 * ±Infinity", [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.trapped_zero_times_infinity s e requires
      """

    law trapped_round_infinity(s, n, mode),
      requires: s in [1, -1] and is_integer(n) and mode in @modes,
      ensures:
        trapped(fn -> Decimal.round(infinity(s), n, mode) end) ==
          {:invalid_operation, "rounding ±Infinity", [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.trapped_round_infinity s n mode requires
      """

    law compare_nan_raises(x),
      requires: finite?(x),
      ensures:
        untrapped_raise(fn -> Decimal.compare(decimal(x), nan(1)) end) ==
          {:invalid_operation, "operation on NaN", [:invalid_operation]} and
          untrapped_raise(fn -> Decimal.compare(nan(1), decimal(x)) end) ==
            {:invalid_operation, "operation on NaN", [:invalid_operation]},
      proof: ~LEAN"""
      exact DecimalLaws.compare_nan_raises x requires
      """

    law add_flags(x, y),
      requires:
        finite?(x) and finite?(y) and exact_sum(x, y) != :zero and
          adjusted(exact_sum(x, y)) >= -6143 and normal?(rounded(exact_sum(x, y))),
      ensures:
        flags_after(fn -> Decimal.add(decimal(x), decimal(y)) end) ==
          expected_flags(exact_sum(x, y)),
      proof: ~LEAN"""
      exact DecimalLaws.add_flags x y requires
      """

    law mult_flags(x, y),
      requires:
        finite?(x) and finite?(y) and elem(x, 1) != 0 and elem(y, 1) != 0 and
          adjusted(product(x, y)) >= -6143 and normal?(rounded(product(x, y))),
      ensures:
        flags_after(fn -> Decimal.mult(decimal(x), decimal(y)) end) ==
          expected_flags(product(x, y)),
      proof: ~LEAN"""
      exact DecimalLaws.mult_flags x y requires
      """

    law div_flags(x, y),
      requires:
        finite?(x) and finite?(y) and elem(x, 1) != 0 and elem(y, 1) != 0 and
          adjusted(quotient(x, y)) >= -6143 and adjusted(quotient(x, y)) < 6144,
      ensures:
        flags_after(fn -> Decimal.div(decimal(x), decimal(y)) end) == expected_div_flags(x, y),
      proof: ~LEAN"""
      exact DecimalLaws.div_flags x y requires
      """

    law div_by_infinity(x, s),
      requires: finite?(x) and s in [1, -1],
      ensures:
        result_flags(fn -> Decimal.div(decimal(x), infinity(s)) end) ==
          {decimal({elem(x, 0) * s, 0, -6176}), [:clamped]},
      proof: ~LEAN"""
      exact DecimalLaws.div_by_infinity x s requires
      """
  end

  def nan(sign), do: %Decimal{sign: sign, coef: :NaN}
  def infinity(sign), do: %Decimal{sign: sign, coef: :inf}
  def zero(exp), do: %Decimal{sign: 1, coef: 0, exp: exp}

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
    Decimal.Context.with(%Decimal.Context{}, fn -> rescue_error(fun) end)
  end

  # As `trapped/1`, with no trap enabled.
  def untrapped_raise(fun) do
    Decimal.Context.with(%Decimal.Context{traps: []}, fn -> rescue_error(fun) end)
  end

  def rescue_error(fun) do
    {:ok, fun.()}
  rescue
    error in Decimal.Error ->
      {error.signal, error.reason, :lists.sort(Decimal.Context.get().flags)}
  end

  # The context flags after running the function, sorted.
  def flags_after(fun) do
    fun.()
    :lists.sort(Decimal.Context.get().flags)
  end

  # The result of the function in the context of a fresh process, the default
  # one, and the context flags it leaves, sorted.
  def result_flags(fun) do
    result = fun.()
    {result, :lists.sort(Decimal.Context.get().flags)}
  end

  # The adjusted exponent: the exponent of the most significant digit.
  def adjusted({_sign, coef, exp}), do: exp + digits(coef) - 1

  # Rounding to 34 digits signals :rounded when it drops digits, and
  # :inexact too when a dropped digit isn't zero.
  def expected_flags({_sign, coef, _exp}) do
    case digits(coef) - 34 do
      drop when drop > 0 ->
        if rem(coef, pow10(drop)) == 0, do: [:rounded], else: [:inexact, :rounded]

      _ ->
        []
    end
  end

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

  # The power of ten that scales the dividend's coefficient to a quotient of
  # at least 36 digits.
  def div_scale({_sign1, coef1, _exp1}, {_sign2, coef2, _exp2}),
    do: max(0, 34 + digits(coef2) - digits(coef1) + 2)

  # x / y truncated to at least 36 digits.
  def quotient({sign1, coef1, exp1} = x, {sign2, coef2, exp2} = y) do
    scale = div_scale(x, y)
    {sign1 * sign2, div(coef1 * pow10(scale), coef2), exp1 - exp2 - scale}
  end

  # Dividing to 34 digits signals :inexact and :rounded when the quotient has
  # a nonzero digit past its 34th. An exact quotient is kept at the exponent
  # of x's minus y's, or below it when it needs digits there, so rounding it
  # to 34 digits signals :rounded alone when its 34 digits end above that
  # exponent.
  def expected_div_flags({_sign1, coef1, _exp1} = x, {_sign2, coef2, _exp2} = y) do
    scale = div_scale(x, y)
    {_sign, coef, _exp} = quotient(x, y)
    drop = digits(coef) - 34

    cond do
      rem(coef1 * pow10(scale), coef2) != 0 or rem(coef, pow10(drop)) != 0 -> [:inexact, :rounded]
      drop > scale -> [:rounded]
      true -> []
    end
  end
end
