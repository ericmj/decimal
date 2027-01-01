defmodule Decimal do
  @moduledoc """
  Decimal arithmetic on arbitrary precision floating-point numbers.

  A number is represented by a signed coefficient and exponent such that: `sign
  * coefficient * 10 ^ exponent`. All numbers are represented and calculated
  exactly, but the result of an operation may be rounded depending on the
  context the operation is performed with, see: `Decimal.Context`. Trailing
  zeros in the coefficient are never truncated to preserve the number of
  significant digits unless explicitly done so.

  There are also special values such as NaN (not a number) and ±Infinity.
  -0 and +0 are two distinct values.
  Some operation results are not defined and will return NaN.
  This kind of NaN is quiet, any operation returning a number will return
  NaN when given a quiet NaN (the NaN value will flow through all operations).

  Exceptional conditions are grouped into signals, each signal has a flag and a
  trap enabler in the context. Whenever a signal is triggered it's flag is set
  in the context and will be set until explicitly cleared. If the signal is trap
  enabled `Decimal.Error` will be raised.

  ## Specifications

    * [IBM's General Decimal Arithmetic Specification](http://speleotrove.com/decimal/decarith.html)
    * [IEEE standard 854-1987](http://web.archive.org/web/20150908012941/http://754r.ucbtest.org/standards/854.pdf)

  This library follows the above specifications for reference of arithmetic
  operation implementations, but the public APIs may differ to provide a
  more idiomatic Elixir interface.

  The specification models the sign of the number as 1, for a negative number,
  and 0 for a positive number. Internally this implementation models the sign as
  1 or -1 such that the complete number will be `sign * coefficient *
  10 ^ exponent` and will refer to the sign in documentation as either *positive*
  or *negative*.

  The default `Decimal.Context` follows IEEE 754 decimal128: `precision` is
  34, `emax` is 6 144, and `emin` is -6 143. Operation results whose adjusted
  exponent is above `emax` overflow. Results whose adjusted exponent is below
  `emin` are subnormal: they are rounded at the exponent `emin - precision + 1`
  (-6 176 by default), so they keep fewer digits the smaller they get. They
  signal subnormal, and also underflow when that rounding is inexact. A zero
  result's exponent is held between `emin - precision + 1` and `emax`,
  signalling clamped when it has to be changed.

  ## Large exponents and untrusted input

  Decimal can represent compact values with very large exponents, such as
  `1e1000000`. These values are valid decimals, but some APIs may need memory
  or CPU proportional to the expanded size of the number.

  `parse/1`, `parse/2`, `cast/1`, `cast/2`, `to_string/2`, and `to_string/3`
  apply IEEE 754 decimal128 limits by default: `:max_digits` of 34,
  `:max_exponent` of 6 144, and a `:max_digits` for output of 6 179
  (precision + emax + 1 — large enough to render any in-range decimal128 in
  any format). These defaults reject the pathological inputs described in
  CVE-2026-32686 without materializing them. Pass options on the explicit
  arities to override; pass `:infinity` to disable a limit entirely.

  `new/1` with an integer and `new/3` take their arguments as given, without
  these limits. Use `cast/1` or `cast/2` to apply them to integers and decimals
  from untrusted input.

  ## Protocol Implementations

  `Decimal` implements the following protocols:

  ### `Inspect`

      iex> inspect(Decimal.new("1.00"))
      "Decimal.new(\\"1.00\\")"

  ### `String.Chars`

      iex> to_string(Decimal.new("1.00"))
      "1.00"

  ### `JSON.Encoder`

  _(If running Elixir 1.18+.)_

  By default, decimals are encoded as strings to preserve precision:

      iex> JSON.encode!(Decimal.new("1.00"))
      "\\"1.00\\""

  To change that, pass a custom encoder to `JSON.encode!/2`. The following encodes
  decimals as floats:

      iex> encoder = fn
      ...>   %Decimal{} = decimal, _encoder ->
      ...>     if Decimal.inf?(decimal) or Decimal.nan?(decimal) do
      ...>       raise ArgumentError, "\#{inspect(decimal)} cannot be encoded to JSON"
      ...>     end
      ...>
      ...>     Decimal.to_string(decimal)
      ...>
      ...>   other, encoder ->
      ...>     JSON.protocol_encode(other, encoder)
      ...> end
      ...>
      iex> JSON.encode!(%{x: Decimal.new("1.00")}, encoder)
      "{\\"x\\":1.00}"

  """

  import Bitwise
  import Kernel, except: [abs: 1, div: 2, max: 2, min: 2, rem: 2, round: 1]
  import Decimal.Macros
  alias Decimal.Context
  alias Decimal.Error

  @power_of_2_to_52 4_503_599_627_370_496
  @power_of_2_to_53 9_007_199_254_740_992

  # `float_pow10/1` answers from a table up to this power of ten. The powers
  # up to 10^22 are exact doubles, the others the nearest double.
  @float_pow10_limit 140

  # `compare/2` and `compare/3` align their operands at the lowest exponent when
  # their exponents are this close, the range `pow10/1` answers from its table.
  @compare_align_limit 104

  @typedoc """
  The coefficient of the power of `10`. Non-negative because the sign is stored separately in `sign`.

    * `non_neg_integer` - when the `t` represents a number, instead of one of the special values below.
    * `:NaN` - Not a Number.
    * `:inf` - Infinity.

  """
  @type coefficient :: non_neg_integer | :NaN | :inf

  @typedoc """
  The exponent to which `10` is raised.
  """
  @type exponent :: integer

  @typedoc """

    * `1` for positive
    * `-1` for negative

  """
  @type sign :: 1 | -1

  @type signal ::
          :invalid_operation
          | :division_by_zero
          | :rounded
          | :inexact
          | :overflow
          | :underflow
          | :subnormal
          | :clamped

  @type compare_result ::
          :lt | :gt | :eq

  @typedoc """
  Rounding algorithm.

  See `Decimal.Context` for more information.
  """
  @type rounding ::
          :down
          | :half_up
          | :half_even
          | :ceiling
          | :floor
          | :half_down
          | :up

  @type parse_option ::
          {:max_digits, non_neg_integer | :infinity}
          | {:max_exponent, non_neg_integer | :infinity}

  @type to_string_option ::
          {:max_digits, non_neg_integer | :infinity}

  # IEEE 754 decimal128 defaults: precision = 34, emax = 6_144, emin = -6_143.
  # The to_string default is precision + emax + 1 (34 + 6_144 + 1), which is
  # the worst-case `:xsd` digit-character count for any in-range decimal128
  # value: the `:normal` worst case plus the fractional zero `:xsd` appends to
  # an integer.
  @default_max_digits 34
  @default_max_exponent 6_144
  @default_to_string_max_digits 6_179

  # A literal map is a compile-time constant, so the limits `parse/1`, `new/1`
  # and `cast/1` always use cost no allocation.
  @default_parse_limits %{max_digits: @default_max_digits, max_exponent: @default_max_exponent}

  # Below 10^2000 the BIF `:erlang.integer_to_binary/1` is fast enough; for
  # larger integers `integer_to_decimal_iodata/3` recursively splits on a
  # power of 10 (down to chunks of `@decimal_conversion_leaf_digits` digits)
  # to avoid the quadratic cost of the BIF on very large bignums.
  @decimal_conversion_direct_limit :erlang.binary_to_integer("1" <> String.duplicate("0", 2_000))
  @decimal_conversion_leaf_digits 1_024

  # Ceiling for seeding `sqrt_loop` from a float estimate: any operand below
  # 10^300 converts to a double without overflow (DBL_MAX ~ 1.8e308). The
  # operand `sqrt/1` scales for the loop has roughly `2 * precision` digits -
  # ~70 at the default precision - so the power-of-ten fallback only triggers
  # for precisions in the hundreds.
  @float_sqrt_seed_limit :erlang.binary_to_integer("1" <> String.duplicate("0", 300))

  # Rational approximation of log10(2) used by `integer_decimal_digit_count/1`
  # to estimate decimal digit count from bit length:
  #
  #     log10(2) ≈ 0.30102999566398119521...
  #     @log10_2_num = round(log10(2) * 2^48) = 84_732_411_018_728
  #     @log10_2_den = 2^48                   = 281_474_976_710_656
  #
  # 2^48 keeps both constants below 2^47/2^48 so `(bits - 1) * @log10_2_num`
  # stays a cheap small-bignum multiply, while the approximation is exact
  # enough that `digits = div((bits - 1) * num, den) + 1` is off by at most
  # one for any bit length we care about; the caller then nudges by ±1.
  @log10_2_num 84_732_411_018_728
  @log10_2_den 281_474_976_710_656
  @normalize_chunk 16
  @normalize_chunk_pow 10_000_000_000_000_000

  @typedoc """
  This implementation models the `sign` as `1` or `-1` such that the complete number will be: `sign * coef * 10 ^ exp`.

    * `coef` - the coefficient of the power of `10`.
    * `exp` - the exponent of the power of `10`.
    * `sign` - `1` for positive, `-1` for negative.

  """
  @type t :: %__MODULE__{
          sign: sign,
          coef: coefficient,
          exp: exponent
        }

  @type decimal :: t | integer | String.t()

  defstruct sign: 1, coef: 0, exp: 0

  defmacrop error(flags, reason, result, context \\ nil) do
    quote bind_quoted: binding() do
      case handle_error(flags, reason, result, context) do
        {:ok, result} -> result
        {:error, error} -> raise Error, error
      end
    end
  end

  @doc """
  Returns `true` if number is NaN, otherwise `false`.

  ## Examples

      iex> Decimal.nan?(Decimal.new("NaN"))
      true

      iex> Decimal.nan?(Decimal.new(42))
      false

  """
  @spec nan?(t) :: boolean
  def nan?(%Decimal{coef: :NaN}), do: true
  def nan?(%Decimal{}), do: false

  @doc """
  Returns `true` if number is ±Infinity, otherwise `false`.

  ## Examples

      iex> Decimal.inf?(Decimal.new("+Infinity"))
      true

      iex> Decimal.inf?(Decimal.new("-Infinity"))
      true

      iex> Decimal.inf?(Decimal.new("1.5"))
      false

  """
  @spec inf?(t) :: boolean
  def inf?(%Decimal{coef: :inf}), do: true
  def inf?(%Decimal{}), do: false

  @doc """
  Returns `true` if argument is a decimal number, otherwise `false`.

  ## Examples

      iex> Decimal.is_decimal(Decimal.new(42))
      true

      iex> Decimal.is_decimal(42)
      false

  Allowed in guard tests on OTP 21+.
  """
  doc_since("1.9.0")
  defmacro is_decimal(term)

  if function_exported?(:erlang, :is_map_key, 2) do
    defmacro is_decimal(term) do
      case __CALLER__.context do
        nil ->
          quote generated: true do
            case unquote(term) do
              %Decimal{} -> true
              _ -> false
            end
          end

        :match ->
          raise ArgumentError,
                "invalid expression in match, is_decimal is not allowed in patterns " <>
                  "such as function clauses, case clauses or on the left side of the = operator"

        :guard ->
          quote do
            is_map(unquote(term)) and :erlang.is_map_key(:__struct__, unquote(term)) and
              :erlang.map_get(:__struct__, unquote(term)) == Decimal
          end
      end
    end
  else
    # TODO: remove when we require Elixir v1.10
    defmacro is_decimal(term) do
      quote generated: true do
        case unquote(term) do
          %Decimal{} -> true
          _ -> false
        end
      end
    end
  end

  @doc """
  The absolute value of given number. Sets the number's sign to positive. A NaN
  keeps its sign.

  ## Examples

      iex> Decimal.abs(Decimal.new("1"))
      Decimal.new("1")

      iex> Decimal.abs(Decimal.new("-1"))
      Decimal.new("1")

      iex> Decimal.abs(Decimal.new("NaN"))
      Decimal.new("NaN")

  """
  @spec abs(t) :: t
  def abs(%Decimal{coef: :NaN} = num), do: num
  def abs(%Decimal{} = num), do: context(%{num | sign: 1})

  @doc """
  Adds two numbers together.

  ## Exceptional conditions

    * If one number is -Infinity and the other +Infinity, `:invalid_operation` will
      be signalled.

  ## Examples

      iex> Decimal.add(1, "1.1")
      Decimal.new("2.1")

      iex> Decimal.add(1, "Inf")
      Decimal.new("Infinity")

  """
  @spec add(decimal, decimal) :: t
  def add(%Decimal{coef: :NaN} = num1, %Decimal{}), do: num1

  def add(%Decimal{}, %Decimal{coef: :NaN} = num2), do: num2

  def add(%Decimal{coef: :inf, sign: sign} = num1, %Decimal{coef: :inf, sign: sign} = num2) do
    if num1.exp > num2.exp do
      num1
    else
      num2
    end
  end

  def add(%Decimal{coef: :inf}, %Decimal{coef: :inf}),
    do: error(:invalid_operation, "adding +Infinity and -Infinity", %Decimal{coef: :NaN})

  def add(%Decimal{coef: :inf} = num1, %Decimal{}), do: num1

  def add(%Decimal{}, %Decimal{coef: :inf} = num2), do: num2

  def add(%Decimal{} = num1, %Decimal{} = num2) do
    %Decimal{sign: sign1, coef: coef1, exp: exp1} = num1
    %Decimal{sign: sign2, coef: coef2, exp: exp2} = num2
    ctx = Context.get()

    cond do
      coef1 == 0 and coef2 == 0 ->
        sign = add_sign(sign1, sign2, 0, ctx)
        context(%Decimal{sign: sign, coef: 0, exp: Kernel.min(exp1, exp2)}, [], false, ctx)

      coef1 == 0 ->
        add_zero(num1, num2, ctx)

      coef2 == 0 ->
        add_zero(num2, num1, ctx)

      # The bounded path below guards against coefficient amplification from an
      # exponent gap (CVE-2026-32686). Equal exponents need no alignment, so
      # there is nothing to amplify: the bounded path would settle on
      # `base_exp == exp1`, scale both coefficients by 10^0 and compute this
      # very sum. Reaching that conclusion costs counting both coefficients'
      # digits, which is all `add_bounded?/3` does.
      exp1 == exp2 ->
        add_coefs(sign1, coef1, sign2, coef2, exp1, ctx)

      add_bounded?(num1, num2, ctx) ->
        add_bounded(num1, num2, ctx)

      true ->
        {coef1, coef2} = add_align(coef1, exp1, coef2, exp2)
        add_coefs(sign1, coef1, sign2, coef2, Kernel.min(exp1, exp2), ctx)
    end
  end

  def add(num1, num2), do: add(decimal(num1), decimal(num2))

  @doc """
  Subtracts second number from the first. Equivalent to `Decimal.add/2` when the
  second number's sign is negated, except that a NaN is returned with its own
  sign.

  ## Exceptional conditions

    * If one number is -Infinity and the other +Infinity `:invalid_operation` will
      be signalled.

  ## Examples

      iex> Decimal.sub(1, "0.1")
      Decimal.new("0.9")

      iex> Decimal.sub(1, "Inf")
      Decimal.new("-Infinity")

  """
  @spec sub(decimal, decimal) :: t
  def sub(%Decimal{} = num1, %Decimal{coef: :NaN} = num2), do: add(num1, num2)

  def sub(%Decimal{} = num1, %Decimal{sign: sign} = num2) do
    add(num1, %{num2 | sign: -sign})
  end

  def sub(num1, num2) do
    sub(decimal(num1), decimal(num2))
  end

  @doc """
  Compares two numbers numerically using a threshold. The numbers are
  considered equal when the second number lies between the first number minus
  the threshold and the first number plus the threshold, inclusive. Otherwise
  the result is the same as for `compare/2`.

  The comparison is exact: the bounds are not rounded to the context
  precision.

  The threshold cannot be negative, and none of the numbers can be a NaN. A NaN
  signals `:invalid_operation` and raises `Decimal.Error` like `compare/2`.

  ## Examples

      iex> Decimal.compare("1.1", 1, "0.2")
      :eq

      iex> Decimal.compare("1.2", 1, "0.1")
      :gt

      iex> Decimal.compare("1.0", "1.2", "0.1")
      :lt
  """
  @spec compare(decimal :: decimal(), decimal :: decimal(), threshold :: decimal()) ::
          compare_result()

  def compare(%Decimal{coef: :NaN} = n1, _n2, _threshold), do: compare_nan(n1)
  def compare(_n1, %Decimal{coef: :NaN} = n2, _threshold), do: compare_nan(n2)
  def compare(_n1, _n2, %Decimal{coef: :NaN} = threshold), do: compare_nan(threshold)

  def compare(_, _, %Decimal{sign: -1, coef: coef}) when coef != 0,
    do: raise(Error, reason: "threshold cannot be negative")

  # Equal exponents need no alignment.
  def compare(
        %Decimal{sign: sign1, coef: coef1, exp: exp},
        %Decimal{sign: sign2, coef: coef2, exp: exp},
        %Decimal{sign: sign3, coef: coef3, exp: exp}
      )
      when is_integer(coef1) and is_integer(coef2) and is_integer(coef3),
      do: compare_difference(sign1 * coef1 - sign2 * coef2, sign3 * coef3)

  def compare(
        %Decimal{sign: sign1, coef: coef1, exp: exp1},
        %Decimal{sign: sign2, coef: coef2, exp: exp2},
        %Decimal{sign: sign3, coef: coef3, exp: exp3}
      )
      when is_integer(coef1) and is_integer(coef2) and is_integer(coef3) do
    # Close exponents cost at most `@compare_align_limit` digits to align, so
    # the bounds are compared as integers. Wider gaps go through `sum_sign/1`,
    # which never aligns more digits than the terms already have.
    base_exp = exp1 |> Kernel.min(exp2) |> Kernel.min(exp3)
    top_exp = exp1 |> Kernel.max(exp2) |> Kernel.max(exp3)

    if top_exp - base_exp <= @compare_align_limit do
      diff = sign1 * coef1 * pow10(exp1 - base_exp) - sign2 * coef2 * pow10(exp2 - base_exp)
      compare_difference(diff, sign3 * coef3 * pow10(exp3 - base_exp))
    else
      cond do
        sum_sign([{sign1, coef1, exp1}, {-sign3, coef3, exp3}, {-sign2, coef2, exp2}]) > 0 -> :gt
        sum_sign([{sign1, coef1, exp1}, {sign3, coef3, exp3}, {-sign2, coef2, exp2}]) < 0 -> :lt
        true -> :eq
      end
    end
  end

  # Finite bounds against an infinite second number.
  def compare(%Decimal{coef: coef1} = n1, %Decimal{coef: :inf} = n2, %Decimal{coef: coef3})
      when is_integer(coef1) and is_integer(coef3),
      do: compare(n1, n2)

  # The first number or the threshold is infinite, so a bound is infinite (or,
  # for ±Infinity - Infinity, invalid) and add/2 and sub/2 return it without
  # rounding.
  def compare(%Decimal{} = n1, %Decimal{} = n2, %Decimal{} = threshold) do
    case1 = compare(Decimal.add(n1, threshold), n2)
    case2 = compare(Decimal.sub(n1, threshold), n2)

    cond do
      (case1 == :gt or case1 == :eq) and (case2 == :lt or case2 == :eq) -> :eq
      case1 == :gt -> :gt
      case2 == :lt -> :lt
    end
  end

  def compare(n1, n2, threshold), do: compare(decimal(n1), decimal(n2), decimal(threshold))

  @doc """
  Compares two numbers numerically. If the first number is greater than the second
  `:gt` is returned, if less than `:lt` is returned, if both numbers are equal
  `:eq` is returned.

  Neither number can be a NaN. A NaN has no order, so it signals
  `:invalid_operation` and raises `Decimal.Error` even when that signal is not
  trapped.

  ## Examples

      iex> Decimal.compare("1.0", 1)
      :eq

      iex> Decimal.compare("Inf", -1)
      :gt

  """
  @spec compare(decimal, decimal) :: compare_result()
  def compare(%Decimal{coef: :NaN} = num1, _num2), do: compare_nan(num1)
  def compare(_num1, %Decimal{coef: :NaN} = num2), do: compare_nan(num2)

  def compare(%Decimal{coef: :inf, sign: sign}, %Decimal{coef: :inf, sign: sign}),
    do: :eq

  def compare(%Decimal{coef: :inf, sign: sign1}, %Decimal{coef: :inf, sign: sign2})
      when sign1 < sign2,
      do: :lt

  def compare(%Decimal{coef: :inf, sign: sign1}, %Decimal{coef: :inf, sign: sign2})
      when sign1 > sign2,
      do: :gt

  def compare(%Decimal{coef: :inf, sign: 1}, _num2), do: :gt
  def compare(%Decimal{coef: :inf, sign: -1}, _num2), do: :lt

  def compare(_num1, %Decimal{coef: :inf, sign: 1}), do: :lt
  def compare(_num1, %Decimal{coef: :inf, sign: -1}), do: :gt

  def compare(%Decimal{coef: 0}, %Decimal{coef: 0}), do: :eq

  def compare(%Decimal{sign: 1}, %Decimal{coef: 0}), do: :gt
  def compare(%Decimal{coef: 0}, %Decimal{sign: 1}), do: :lt
  def compare(%Decimal{sign: -1}, %Decimal{coef: 0}), do: :lt
  def compare(%Decimal{coef: 0}, %Decimal{sign: -1}), do: :gt

  def compare(%Decimal{sign: 1}, %Decimal{sign: -1}), do: :gt
  def compare(%Decimal{sign: -1}, %Decimal{sign: 1}), do: :lt

  # With equal exponents the adjusted exponents differ exactly as the
  # coefficient lengths do, so the coefficients decide it on their own and no
  # digits need counting.
  def compare(%Decimal{sign: sign, coef: coef1, exp: exp}, %Decimal{coef: coef2, exp: exp}),
    do: compare_coefs(sign, coef1, coef2)

  # Close exponents cost at most `@compare_align_limit` digits to align, which
  # is cheaper than counting both coefficients' digits.
  def compare(%Decimal{sign: sign, coef: coef1, exp: exp1}, %Decimal{coef: coef2, exp: exp2})
      when exp1 - exp2 <= @compare_align_limit and exp2 - exp1 <= @compare_align_limit do
    {coef1, coef2} = add_align(coef1, exp1, coef2, exp2)
    compare_coefs(sign, coef1, coef2)
  end

  def compare(%Decimal{} = num1, %Decimal{} = num2) do
    adjusted_exp1 = adjust_exp(num1)
    adjusted_exp2 = adjust_exp(num2)

    sign =
      cond do
        adjusted_exp1 == adjusted_exp2 ->
          {coef1, coef2} = add_align(num1.coef, num1.exp, num2.coef, num2.exp)

          cond do
            coef1 == coef2 -> 0
            coef1 < coef2 -> -num1.sign
            true -> num1.sign
          end

        adjusted_exp1 < adjusted_exp2 ->
          -num1.sign

        true ->
          num1.sign
      end

    case sign do
      0 -> :eq
      1 -> :gt
      -1 -> :lt
    end
  end

  def compare(num1, num2) do
    compare(decimal(num1), decimal(num2))
  end

  @compile {:inline, compare_coefs: 3, compare_difference: 2}

  # Orders `n1 - n2` against the bounds `-threshold` and `threshold`, all three
  # aligned at one exponent.
  defp compare_difference(diff, threshold) when diff > threshold, do: :gt
  defp compare_difference(diff, threshold) when diff < -threshold, do: :lt
  defp compare_difference(_diff, _threshold), do: :eq

  # Orders two numbers of the same sign by their coefficients aligned at one
  # exponent.
  defp compare_coefs(_sign, coef, coef), do: :eq
  defp compare_coefs(1, coef1, coef2) when coef1 < coef2, do: :lt
  defp compare_coefs(1, _coef1, _coef2), do: :gt
  defp compare_coefs(-1, coef1, coef2) when coef1 < coef2, do: :gt
  defp compare_coefs(-1, _coef1, _coef2), do: :lt

  # The flag is recorded and a trap raises as for any invalid operation, but an
  # untrapped signal raises too: an ordering has no NaN to return.
  defp compare_nan(num) do
    error(:invalid_operation, "operation on NaN", num)
    raise Error, signal: :invalid_operation, reason: "operation on NaN"
  end

  # The sign (-1, 0 or 1) of the exact sum of finite `{sign, coef, exp}` terms,
  # without rounding and without materializing the gap between their exponents.
  #
  # Terms are added from the largest adjusted exponent down. A nonzero partial
  # sum is a nonzero multiple of 10^exp, so its magnitude is at least 10^exp.
  # Once the next term's adjusted exponent is below exp - 1, every remaining
  # term is below 10^(exp - 1), and fewer than ten of them can't reach 10^exp,
  # so the partial sum's sign is final. Otherwise the next term's exponent is
  # within its own digit count of exp, so aligning the two costs no more
  # digits than the terms already have.
  defp sum_sign(terms) do
    terms
    |> sum_terms([])
    |> List.keysort(0)
    |> :lists.reverse()
    |> sum_sign(0, nil)
  end

  # Drops the zero terms and keys the others by adjusted exponent, as
  # `{adjusted_exp, signed_coef, exp}`.
  defp sum_terms([], acc), do: acc
  defp sum_terms([{_sign, 0, _exp} | rest], acc), do: sum_terms(rest, acc)

  defp sum_terms([{sign, coef, exp} | rest], acc) do
    sum_terms(rest, [{exp + coef_length(coef) - 1, sign * coef, exp} | acc])
  end

  defp sum_sign([], int, _exp), do: integer_sign(int)

  defp sum_sign([{_adjusted_exp, value, term_exp} | rest], 0, _exp) do
    sum_sign(rest, value, term_exp)
  end

  defp sum_sign([{adjusted_exp, value, term_exp} | rest], int, exp) do
    if adjusted_exp < exp - 1 do
      integer_sign(int)
    else
      base = Kernel.min(exp, term_exp)
      int = int * pow10(exp - base) + value * pow10(term_exp - base)
      sum_sign(rest, int, base)
    end
  end

  @compile {:inline, adjust_exp: 1}

  defp adjust_exp(%Decimal{coef: coef, exp: exp}) do
    coef_adjustment = coef_length(coef)
    exp + coef_adjustment - 1
  end

  # The ladder compares only against literals that fit a machine word
  # (2^59 - 1 is the largest), so each rung is a register compare. Bignums
  # leave it after two rungs, because comparing them costs an order of
  # magnitude more than the bit-length estimate they fall through to.
  defp coef_length(coef) when coef < 1_000_000_000 do
    cond do
      coef < 10 -> 1
      coef < 100 -> 2
      coef < 1_000 -> 3
      coef < 10_000 -> 4
      coef < 100_000 -> 5
      coef < 1_000_000 -> 6
      coef < 10_000_000 -> 7
      coef < 100_000_000 -> 8
      true -> 9
    end
  end

  defp coef_length(coef) when coef <= 576_460_752_303_423_487 do
    cond do
      coef < 10_000_000_000 -> 10
      coef < 100_000_000_000 -> 11
      coef < 1_000_000_000_000 -> 12
      coef < 10_000_000_000_000 -> 13
      coef < 100_000_000_000_000 -> 14
      coef < 1_000_000_000_000_000 -> 15
      coef < 10_000_000_000_000_000 -> 16
      coef < 100_000_000_000_000_000 -> 17
      true -> 18
    end
  end

  # One more rung for the bignums that are still 18 digits: the estimate costs
  # about ten comparisons, so this one pays for itself.
  defp coef_length(coef) when coef < 1_000_000_000_000_000_000, do: 18
  defp coef_length(coef), do: integer_decimal_digit_count(coef)

  @deprecated "Use compare/2 instead"
  @spec cmp(decimal, decimal) :: :lt | :eq | :gt
  def cmp(num1, num2) do
    compare(num1, num2)
  end

  @doc """
  Compares two numbers numerically and returns `true` if they are equal,
  otherwise `false`. If one of the operands is a quiet NaN this operation
  will always return `false`.

  ## Examples

      iex> Decimal.equal?("1.0", 1)
      true

      iex> Decimal.equal?(1, -1)
      false

  """
  @spec equal?(decimal, decimal) :: boolean
  def equal?(num1, num2) do
    eq?(num1, num2)
  end

  @doc """
  Compares two numbers numerically and returns `true` if they are equal,
  otherwise `false`. If one of the operands is a quiet NaN this operation
  will always return `false`.

  ## Examples

      iex> Decimal.eq?("1.0", 1)
      true

      iex> Decimal.eq?(1, -1)
      false

  """
  doc_since("1.8.0")
  @spec eq?(decimal, decimal) :: boolean
  def eq?(%Decimal{coef: :NaN}, _num2), do: false
  def eq?(_num1, %Decimal{coef: :NaN}), do: false
  def eq?(num1, num2), do: compare(num1, num2) == :eq

  @doc """
  It compares the equality of two numbers. If the second number is within
  the range of first - threshold and first + threshold, it returns true;
  otherwise, it returns false.

  ## Examples

      iex> Decimal.eq?("1.0", 1, "0")
      true

      iex> Decimal.eq?("1.2", 1, "0.1")
      false

      iex> Decimal.eq?("1.2", 1, "0.2")
      true

      iex> Decimal.eq?(1, -1, "0.0")
      false

  """
  doc_since("2.2.0")
  @spec eq?(decimal :: decimal(), decimal :: decimal(), threshold :: decimal()) :: boolean()
  def eq?(num1, num2, threshold), do: compare(num1, num2, threshold) == :eq

  @doc """
  Compares two numbers numerically and returns `true` if the first argument
  is greater than the second, otherwise `false`. If one the operands is a
  quiet NaN this operation will always return `false`.

  ## Examples

      iex> Decimal.gt?("1.3", "1.2")
      true

      iex> Decimal.gt?("1.2", "1.3")
      false

  """
  doc_since("1.8.0")
  @spec gt?(decimal, decimal) :: boolean
  def gt?(%Decimal{coef: :NaN}, _num2), do: false
  def gt?(_num1, %Decimal{coef: :NaN}), do: false
  def gt?(num1, num2), do: compare(num1, num2) == :gt

  @doc """
  Compares two numbers numerically and returns `true` if the first number is
  less than the second number, otherwise `false`. If one of the operands is a
  quiet NaN this operation will always return `false`.

  ## Examples

      iex> Decimal.lt?("1.1", "1.2")
      true

      iex> Decimal.lt?("1.4", "1.2")
      false

  """
  doc_since("1.8.0")
  @spec lt?(decimal, decimal) :: boolean
  def lt?(%Decimal{coef: :NaN}, _num2), do: false
  def lt?(_num1, %Decimal{coef: :NaN}), do: false
  def lt?(num1, num2), do: compare(num1, num2) == :lt

  @doc """
  Compares two numbers numerically and returns `true` if
  the first argument is greater than or equal the second,
  otherwise `false`.

  If one the operands is a quiet NaN this operation
  will always return `false`.

  ## Examples

      iex> Decimal.gte?("1.3", "1.3")
      true

      iex> Decimal.gte?("1.3", "1.2")
      true

      iex> Decimal.gte?("1.2", "1.3")
      false

  """
  doc_since("2.2.0")
  @spec gte?(decimal, decimal) :: boolean

  def gte?(%Decimal{coef: :NaN}, _num2), do: false
  def gte?(_num1, %Decimal{coef: :NaN}), do: false

  def gte?(num1, num2) do
    case compare(num1, num2) do
      :gt -> true
      :eq -> true
      _ -> false
    end
  end

  @doc """
  Compares two numbers numerically and returns `true` if
  the first number is less than or equal the second number,
  otherwise `false`.

  If one of the operands is a quiet NaN this operation
  will always return `false`.

  ## Examples

      iex> Decimal.lte?("1.1", "1.1")
      true

      iex> Decimal.lte?("1.1", "1.2")
      true

      iex> Decimal.lte?("1.4", "1.2")
      false

  """
  doc_since("2.2.0")
  @spec lte?(decimal, decimal) :: boolean

  def lte?(%Decimal{coef: :NaN}, _num2), do: false
  def lte?(_num1, %Decimal{coef: :NaN}), do: false

  def lte?(num1, num2) do
    case compare(num1, num2) do
      :lt -> true
      :eq -> true
      _ -> false
    end
  end

  @doc """
  Divides two numbers.

  ## Exceptional conditions

    * If both numbers are ±Infinity `:invalid_operation` is signalled.
    * If both numbers are ±0 `:invalid_operation` is signalled.
    * If second number (denominator) is ±0 `:division_by_zero` is signalled.

  ## Examples

      iex> Decimal.div(3, 4)
      Decimal.new("0.75")

      iex> Decimal.div("Inf", -1)
      Decimal.new("-Infinity")

  """
  @spec div(decimal, decimal) :: t
  def div(%Decimal{coef: :NaN} = num1, %Decimal{}), do: num1

  def div(%Decimal{}, %Decimal{coef: :NaN} = num2), do: num2

  def div(%Decimal{coef: :inf}, %Decimal{coef: :inf}),
    do: error(:invalid_operation, "±Infinity / ±Infinity", %Decimal{coef: :NaN})

  def div(%Decimal{sign: sign1, coef: :inf} = num1, %Decimal{sign: sign2}) do
    sign = if sign1 == sign2, do: 1, else: -1
    %{num1 | sign: sign}
  end

  # A finite number divided by ±Infinity is zero at etiny, the smallest
  # exponent the context allows. Without an emin there is no etiny, and the
  # zero takes the exponent the operands give it.
  def div(%Decimal{sign: sign1, exp: exp1}, %Decimal{sign: sign2, coef: :inf, exp: exp2}) do
    sign = if sign1 == sign2, do: 1, else: -1
    ctx = Context.get()

    case ctx.emin do
      :infinity -> context(%Decimal{sign: sign, coef: 0, exp: exp1 - exp2}, [], false, ctx)
      _emin -> context(%Decimal{sign: sign, coef: 0, exp: etiny(ctx)}, [:clamped], false, ctx)
    end
  end

  def div(%Decimal{coef: 0}, %Decimal{coef: 0}),
    do: error(:invalid_operation, "0 / 0", %Decimal{coef: :NaN})

  def div(%Decimal{sign: sign1}, %Decimal{sign: sign2, coef: 0}) do
    sign = if sign1 == sign2, do: 1, else: -1
    error(:division_by_zero, nil, %Decimal{sign: sign, coef: :inf})
  end

  def div(%Decimal{} = num1, %Decimal{} = num2) do
    %Decimal{sign: sign1, coef: coef1, exp: exp1} = num1
    %Decimal{sign: sign2, coef: coef2, exp: exp2} = num2
    sign = if sign1 == sign2, do: 1, else: -1

    if coef1 == 0 do
      context(%Decimal{sign: sign, coef: 0, exp: exp1 - exp2}, [])
    else
      ctx = Context.get()
      {coef1, coef2, adjust} = div_adjust(coef1, coef2)
      {coef, adjust, rem, signals, digits} = div_calc(coef1, coef2, adjust, ctx.precision)

      # `rem` is the leftover of the division below the digits we kept.
      # It must be carried into rounding as the sticky bit: a nonzero `rem`
      # means the true quotient lies strictly beyond the last computed digit,
      # so a guard digit of 5 is not an exact tie (`:half_even`/`:half_down`)
      # and a guard digit of 0 is still nonzero for `:ceiling`/`:floor`/`:up`.
      # Without it, ~5% of inexact divisions round the wrong way.
      context(
        %Decimal{sign: sign, coef: coef, exp: exp1 - exp2 - adjust},
        signals,
        rem != 0,
        ctx,
        digits
      )
    end
  end

  def div(num1, num2) do
    div(decimal(num1), decimal(num2))
  end

  @doc """
  Divides two numbers and returns the integer part.

  ## Exceptional conditions

    * If both numbers are ±Infinity `:invalid_operation` is signalled.
    * If both numbers are ±0 `:invalid_operation` is signalled.
    * If second number (denominator) is ±0 `:division_by_zero` is signalled.

  ## Examples

      iex> Decimal.div_int(5, 2)
      Decimal.new("2")

      iex> Decimal.div_int("Inf", -1)
      Decimal.new("-Infinity")

  """
  @spec div_int(decimal, decimal) :: t
  def div_int(%Decimal{coef: :NaN} = num1, %Decimal{}), do: num1

  def div_int(%Decimal{}, %Decimal{coef: :NaN} = num2), do: num2

  def div_int(%Decimal{coef: :inf}, %Decimal{coef: :inf}),
    do: error(:invalid_operation, "±Infinity / ±Infinity", %Decimal{coef: :NaN})

  def div_int(%Decimal{sign: sign1, coef: :inf} = num1, %Decimal{sign: sign2}) do
    sign = if sign1 == sign2, do: 1, else: -1
    %{num1 | sign: sign}
  end

  def div_int(%Decimal{sign: sign1}, %Decimal{sign: sign2, coef: :inf}) do
    sign = if sign1 == sign2, do: 1, else: -1
    context(%Decimal{sign: sign, coef: 0, exp: 0})
  end

  def div_int(%Decimal{coef: 0}, %Decimal{coef: 0}),
    do: error(:invalid_operation, "0 / 0", %Decimal{coef: :NaN})

  def div_int(%Decimal{sign: sign1}, %Decimal{sign: sign2, coef: 0}) do
    div_sign = if sign1 == sign2, do: 1, else: -1
    error(:division_by_zero, nil, %Decimal{sign: div_sign, coef: :inf})
  end

  def div_int(%Decimal{} = num1, %Decimal{} = num2) do
    %Decimal{sign: sign1, coef: coef1, exp: exp1} = num1
    %Decimal{sign: sign2, coef: coef2, exp: exp2} = num2
    div_sign = if sign1 == sign2, do: 1, else: -1
    ctx = Context.get()

    case integer_division(div_sign, coef1, exp1, coef2, exp2, ctx.precision) do
      {:ok, result} ->
        context(result, [], false, ctx)

      :zero ->
        context(%Decimal{sign: div_sign, coef: 0, exp: 0}, [], false, ctx)

      {:error, error, reason, num} ->
        error(error, reason, num, ctx)
    end
  end

  def div_int(num1, num2) do
    div_int(decimal(num1), decimal(num2))
  end

  @doc """
  Remainder of integer division of two numbers. The result will have the sign of
  the first number.

  ## Exceptional conditions

    * If both numbers are ±Infinity `:invalid_operation` is signalled.
    * If first number (numerator) is ±Infinity `:invalid_operation` is signalled.
    * If both numbers are ±0 `:invalid_operation` is signalled.
    * If second number (denominator) is ±0 `:division_by_zero` is signalled.

  ## Examples

      iex> Decimal.rem(5, 2)
      Decimal.new("1")

  """
  @spec rem(decimal, decimal) :: t
  def rem(%Decimal{coef: :NaN} = num1, %Decimal{}), do: num1

  def rem(%Decimal{}, %Decimal{coef: :NaN} = num2), do: num2

  def rem(%Decimal{coef: :inf}, %Decimal{coef: :inf}),
    do: error(:invalid_operation, "±Infinity / ±Infinity", %Decimal{coef: :NaN})

  def rem(%Decimal{coef: :inf}, %Decimal{}),
    do: error(:invalid_operation, "remainder of ±Infinity", %Decimal{coef: :NaN})

  def rem(%Decimal{} = num1, %Decimal{coef: :inf}), do: context(num1)

  def rem(%Decimal{coef: 0}, %Decimal{coef: 0}),
    do: error(:invalid_operation, "0 / 0", %Decimal{coef: :NaN})

  def rem(%Decimal{sign: sign1}, %Decimal{coef: 0}),
    do: error(:division_by_zero, nil, %Decimal{sign: sign1, coef: 0})

  def rem(%Decimal{} = num1, %Decimal{} = num2) do
    %Decimal{sign: sign1, coef: coef1, exp: exp1} = num1
    %Decimal{sign: sign2, coef: coef2, exp: exp2} = num2

    div_sign = if sign1 == sign2, do: 1, else: -1
    ctx = Context.get()

    case integer_division(div_sign, coef1, exp1, coef2, exp2, ctx.precision) do
      {:ok, result} ->
        exact_rem(num1, num2, result, [], ctx)

      :zero ->
        zero_quotient_rem(num1, num2, ctx)

      {:error, error, reason, num} ->
        error(error, reason, num, ctx)
    end
  end

  def rem(num1, num2) do
    rem(decimal(num1), decimal(num2))
  end

  @doc """
  Integer division of two numbers and the remainder. Should be used when both
  `div_int/2` and `rem/2` is needed. Equivalent to: `{Decimal.div_int(x, y),
  Decimal.rem(x, y)}`.

  ## Exceptional conditions

    * If both numbers are ±Infinity `:invalid_operation` is signalled.
    * If first number (numerator) is ±Infinity `:invalid_operation` is signalled.
    * If both numbers are ±0 `:invalid_operation` is signalled.
    * If second number (denominator) is ±0 `:division_by_zero` is signalled.

  ## Examples

      iex> Decimal.div_rem(5, 2)
      {Decimal.new(2), Decimal.new(1)}

  """
  @spec div_rem(decimal, decimal) :: {t, t}
  def div_rem(%Decimal{coef: :NaN} = num1, %Decimal{}), do: {num1, num1}

  def div_rem(%Decimal{}, %Decimal{coef: :NaN} = num2), do: {num2, num2}

  def div_rem(%Decimal{coef: :inf}, %Decimal{coef: :inf}) do
    numbers = {%Decimal{coef: :NaN}, %Decimal{coef: :NaN}}
    error(:invalid_operation, "±Infinity / ±Infinity", numbers)
  end

  def div_rem(%Decimal{sign: sign1, coef: :inf} = num1, %Decimal{sign: sign2}) do
    sign = if sign1 == sign2, do: 1, else: -1
    rem_error = error(:invalid_operation, "remainder of ±Infinity", %Decimal{coef: :NaN})
    {%{num1 | sign: sign}, rem_error}
  end

  def div_rem(%Decimal{sign: sign1} = num1, %Decimal{sign: sign2, coef: :inf}) do
    sign = if sign1 == sign2, do: 1, else: -1
    {context(%Decimal{sign: sign, coef: 0, exp: 0}), context(num1)}
  end

  def div_rem(%Decimal{coef: 0}, %Decimal{coef: 0}) do
    error = error(:invalid_operation, "0 / 0", %Decimal{coef: :NaN})
    {error, error}
  end

  def div_rem(%Decimal{sign: sign1}, %Decimal{sign: sign2, coef: 0}) do
    div_sign = if sign1 == sign2, do: 1, else: -1
    div_error = error(:division_by_zero, nil, %Decimal{sign: div_sign, coef: :inf})
    rem_error = error(:division_by_zero, nil, %Decimal{sign: sign1, coef: 0})
    {div_error, rem_error}
  end

  def div_rem(%Decimal{} = num1, %Decimal{} = num2) do
    %Decimal{sign: sign1, coef: coef1, exp: exp1} = num1
    %Decimal{sign: sign2, coef: coef2, exp: exp2} = num2
    div_sign = if sign1 == sign2, do: 1, else: -1
    ctx = Context.get()

    case integer_division(div_sign, coef1, exp1, coef2, exp2, ctx.precision) do
      {:ok, result} ->
        # The quotient's signals are recorded together with the remainder's,
        # so a trap raises with the flags of both.
        {quotient, signals} =
          exponent_limits(result, coef_length(result.coef), ctx, result, false)

        {quotient, exact_rem(num1, num2, result, signals, ctx)}

      :zero ->
        {context(%Decimal{sign: div_sign, coef: 0, exp: 0}, [], false, ctx),
         zero_quotient_rem(num1, num2, ctx)}

      {:error, error, reason, num} ->
        error(error, reason, {num, num}, ctx)
    end
  end

  def div_rem(num1, num2) do
    div_rem(decimal(num1), decimal(num2))
  end

  @doc """
  Compares two values numerically and returns the maximum. Unlike most other
  functions in `Decimal` if a number is NaN the result will be the other number.
  Only if both numbers are NaN will NaN be returned.

  ## Examples

      iex> Decimal.max(1, "2.0")
      Decimal.new("2.0")

      iex> Decimal.max(1, "NaN")
      Decimal.new("1")

      iex> Decimal.max("NaN", "NaN")
      Decimal.new("NaN")

  """
  @spec max(decimal, decimal) :: t
  def max(%Decimal{coef: :NaN} = num1, %Decimal{coef: :NaN}), do: num1

  def max(%Decimal{coef: :NaN}, %Decimal{} = num2), do: context(num2)

  def max(%Decimal{} = num1, %Decimal{coef: :NaN}), do: context(num1)

  def max(%Decimal{sign: sign1, exp: exp1} = num1, %Decimal{sign: sign2, exp: exp2} = num2) do
    case compare(num1, num2) do
      :lt ->
        num2

      :gt ->
        num1

      :eq ->
        cond do
          sign1 != sign2 ->
            if sign1 == 1, do: num1, else: num2

          sign1 == 1 ->
            if exp1 > exp2, do: num1, else: num2

          sign1 == -1 ->
            if exp1 < exp2, do: num1, else: num2
        end
    end
    |> context()
  end

  def max(num1, num2) do
    max(decimal(num1), decimal(num2))
  end

  @doc """
  Compares two values numerically and returns the minimum. Unlike most other
  functions in `Decimal` if a number is NaN the result will be the other number.
  Only if both numbers are NaN will NaN be returned.

  ## Examples

      iex> Decimal.min(1, "2.0")
      Decimal.new("1")

      iex> Decimal.min(1, "NaN")
      Decimal.new("1")

      iex> Decimal.min("NaN", "NaN")
      Decimal.new("NaN")

  """
  @spec min(decimal, decimal) :: t
  def min(%Decimal{coef: :NaN} = num1, %Decimal{coef: :NaN}), do: num1

  def min(%Decimal{coef: :NaN}, %Decimal{} = num2), do: context(num2)

  def min(%Decimal{} = num1, %Decimal{coef: :NaN}), do: context(num1)

  def min(%Decimal{sign: sign1, exp: exp1} = num1, %Decimal{sign: sign2, exp: exp2} = num2) do
    case compare(num1, num2) do
      :lt ->
        num1

      :gt ->
        num2

      :eq ->
        cond do
          sign1 != sign2 ->
            if sign1 == -1, do: num1, else: num2

          sign1 == 1 ->
            if exp1 < exp2, do: num1, else: num2

          sign1 == -1 ->
            if exp1 > exp2, do: num1, else: num2
        end
    end
    |> context()
  end

  def min(num1, num2) do
    min(decimal(num1), decimal(num2))
  end

  @doc """
  Negates the given number.

  ## Examples

      iex> Decimal.negate(1)
      Decimal.new("-1")

      iex> Decimal.negate("-Inf")
      Decimal.new("Infinity")

  """
  doc_since("1.9.0")
  @spec negate(decimal) :: t
  def negate(%Decimal{coef: :NaN} = num), do: num

  def negate(%Decimal{coef: 0, sign: sign} = num) do
    sign = if Context.get().rounding == :floor, do: -sign, else: 1
    context(%{num | sign: sign})
  end

  def negate(%Decimal{sign: sign} = num), do: context(%{num | sign: -sign})
  def negate(num), do: negate(decimal(num))

  @doc """
  Applies the context to the given number rounding it to specified precision.
  """
  doc_since("1.9.0")
  @spec apply_context(t) :: t
  def apply_context(%Decimal{} = num), do: context(num)

  @doc """
  Returns `true` if given number is positive, otherwise `false`.

  ## Examples

      iex> Decimal.positive?(Decimal.new("42"))
      true

      iex> Decimal.positive?(Decimal.new("-42"))
      false

      iex> Decimal.positive?(Decimal.new("0"))
      false

      iex> Decimal.positive?(Decimal.new("NaN"))
      false

  """
  doc_since("1.5.0")
  @spec positive?(t) :: boolean
  def positive?(%Decimal{coef: :NaN}), do: false
  def positive?(%Decimal{coef: 0}), do: false
  def positive?(%Decimal{sign: -1}), do: false
  def positive?(%Decimal{sign: 1}), do: true

  @doc """
  Returns `true` if given number is negative, otherwise `false`.

  ## Examples

      iex> Decimal.negative?(Decimal.new("-42"))
      true

      iex> Decimal.negative?(Decimal.new("42"))
      false

      iex> Decimal.negative?(Decimal.new("0"))
      false

      iex> Decimal.negative?(Decimal.new("NaN"))
      false

  """
  doc_since("1.5.0")
  @spec negative?(t) :: boolean
  def negative?(%Decimal{coef: :NaN}), do: false
  def negative?(%Decimal{coef: 0}), do: false
  def negative?(%Decimal{sign: 1}), do: false
  def negative?(%Decimal{sign: -1}), do: true

  @doc """
  Multiplies two numbers.

  ## Exceptional conditions

    * If one number is ±0 and the other is ±Infinity `:invalid_operation` is
      signalled.

  ## Examples

      iex> Decimal.mult("0.5", 3)
      Decimal.new("1.5")

      iex> Decimal.mult("Inf", -1)
      Decimal.new("-Infinity")

  """
  @spec mult(decimal, decimal) :: t
  def mult(%Decimal{coef: :NaN} = num1, %Decimal{}), do: num1

  def mult(%Decimal{}, %Decimal{coef: :NaN} = num2), do: num2

  def mult(%Decimal{coef: 0}, %Decimal{coef: :inf}),
    do: error(:invalid_operation, "0 * ±Infinity", %Decimal{coef: :NaN})

  def mult(%Decimal{coef: :inf}, %Decimal{coef: 0}),
    do: error(:invalid_operation, "0 * ±Infinity", %Decimal{coef: :NaN})

  def mult(%Decimal{sign: sign1, coef: :inf, exp: exp1}, %Decimal{sign: sign2, exp: exp2}) do
    sign = if sign1 == sign2, do: 1, else: -1
    # exponent?
    %Decimal{sign: sign, coef: :inf, exp: exp1 + exp2}
  end

  def mult(%Decimal{sign: sign1, exp: exp1}, %Decimal{sign: sign2, coef: :inf, exp: exp2}) do
    sign = if sign1 == sign2, do: 1, else: -1
    # exponent?
    %Decimal{sign: sign, coef: :inf, exp: exp1 + exp2}
  end

  def mult(%Decimal{} = num1, %Decimal{} = num2) do
    %Decimal{sign: sign1, coef: coef1, exp: exp1} = num1
    %Decimal{sign: sign2, coef: coef2, exp: exp2} = num2
    sign = if sign1 == sign2, do: 1, else: -1
    %Decimal{sign: sign, coef: coef1 * coef2, exp: exp1 + exp2} |> context()
  end

  def mult(num1, num2) do
    mult(decimal(num1), decimal(num2))
  end

  @doc """
  Normalizes the given decimal: removes trailing zeros from coefficient while
  keeping the number numerically equivalent by increasing the exponent.

  ## Examples

      iex> Decimal.normalize(Decimal.new("1.00"))
      Decimal.new("1")

      iex> Decimal.normalize(Decimal.new("1.01"))
      Decimal.new("1.01")

  """
  doc_since("1.9.0")
  @spec normalize(t) :: t
  def normalize(%Decimal{coef: :NaN} = num), do: num

  def normalize(%Decimal{coef: :inf} = num) do
    # exponent?
    %{num | exp: 0}
  end

  # The context applies to the number as given, so it signals `:rounded` for
  # trailing zeros that rounding drops and `:clamped` for a zero whose exponent
  # is out of range. Rounding can also end the coefficient in zeros, as
  # 10^35 - 1 rounds to 10^33 at exponent 2, and a subnormal value can round
  # to zero.
  def normalize(%Decimal{} = num) do
    num |> context() |> strip_rounded()
  end

  defp strip_rounded(%Decimal{coef: coef, exp: exp} = num)
       when is_integer(coef) and Kernel.rem(coef, 10) == 0 do
    {coef, exp} = strip_trailing_zeros(coef, exp)
    %{num | coef: coef, exp: exp}
  end

  defp strip_rounded(num), do: num

  @doc """
  Rounds the given number to specified decimal places with the given strategy
  (default is to round to nearest one). If places is negative, at least that
  many digits to the left of the decimal point will be zero.

  This is the quantize operation of the General Decimal Arithmetic spec, so
  the result always has the exponent `-places`. `:rounded` is signalled when
  digits of a nonzero coefficient are discarded, and `:inexact` when any of
  them is nonzero.

  `:invalid_operation` is signalled and the result is NaN when the number is
  ±Infinity, when `-places` is outside the exponent range of the context,
  `emin - precision + 1` to `emax`, or when the result would need more digits
  than the precision or an adjusted exponent above `emax`. The signal is
  trapped by default, raising `Decimal.Error`.

  See `Decimal.Context` for more information about rounding algorithms.

  ## Examples

      iex> Decimal.round("1.234")
      Decimal.new("1")

      iex> Decimal.round("1.234", 1)
      Decimal.new("1.2")

      iex> Decimal.round("1.5", 40)
      ** (Decimal.Error) invalid_operation: result has more digits than the precision

  """
  @spec round(decimal, integer, rounding) :: t
  def round(num, places \\ 0, mode \\ :half_up)

  def round(%Decimal{coef: :NaN} = num, _, _), do: num

  def round(%Decimal{coef: :inf}, _, _),
    do: error(:invalid_operation, "rounding ±Infinity", %Decimal{coef: :NaN})

  def round(%Decimal{sign: sign, coef: coef, exp: exp} = num, n, mode) do
    ctx = Context.get()
    target_exp = -n

    cond do
      not exponent_in_range?(target_exp, ctx) ->
        error(:invalid_operation, "places outside the exponent range", %Decimal{coef: :NaN}, ctx)

      coef == 0 ->
        %Decimal{sign: sign, coef: 0, exp: target_exp}

      reason = quantize_invalid(adjust_exp(num), target_exp, ctx) ->
        error(:invalid_operation, reason, %Decimal{coef: :NaN}, ctx)

      true ->
        # Rounded counts discarded zeros too, so it is decided before the
        # trailing zeros are stripped.
        rounded? = exp < target_exp
        {coef, exp} = strip_trailing_zeros(coef, exp)
        {value, signals, digits} = do_round(sign, coef, exp, target_exp, mode)
        signals = if rounded?, do: put_uniq(signals, :rounded), else: signals

        # A carry can still add a digit, or push the adjusted exponent past
        # `emax`. Otherwise the result fits the context, which only adds
        # `:subnormal`.
        if reason = quantize_invalid(adjust_exp(value), target_exp, ctx) do
          error(:invalid_operation, reason, %Decimal{coef: :NaN}, ctx)
        else
          # Reversed as `merge_signals/3` reverses the precision step's signals,
          # so the flags read `[:inexact, :rounded]` as for a rounded `add/2`.
          context(value, :lists.reverse(signals), false, ctx, digits)
        end
    end
  end

  def round(num, n, mode) do
    round(decimal(num), n, mode)
  end

  @doc """
  Finds the square root.

  ## Examples

      iex> Decimal.sqrt("100")
      Decimal.new("10")

  """
  doc_since("1.7.0")
  @spec sqrt(decimal) :: t
  def sqrt(%Decimal{coef: :NaN} = num), do: num

  def sqrt(%Decimal{coef: 0, exp: exp} = num),
    do: context(%{num | exp: exp >>> 1})

  def sqrt(%Decimal{sign: -1}),
    do: error(:invalid_operation, "less than zero", %Decimal{coef: :NaN})

  def sqrt(%Decimal{sign: 1, coef: :inf} = num),
    do: num

  def sqrt(%Decimal{sign: 1, coef: coef, exp: exp}) do
    ctx = Context.get()
    precision = ctx.precision + 1
    num_digits = coef_length(coef)

    # Since the root is calculated from integer operations only, it must be
    # large enough to contain the desired precision. Calculate the amount of
    # `shift` required (powers of 10).
    case exp &&& 1 do
      0 ->
        # To get the desired `shift`, subtract the precision of `coef`'s square
        # root from the desired precision.
        #
        # If `coef` is 10_000, the root is 100 (3 digits of precision).
        # If `coef` is 100, the root is 10 (2 digits of precision).
        shift = precision - ((num_digits + 1) >>> 1)
        do_sqrt(coef, shift, exp, ctx)

      _ ->
        # If `exp` is odd, multiply `coef` by 10 and reduce shift by 1/2. `exp`
        # must be even so the root's exponent is an integer.
        shift = precision - ((num_digits >>> 1) + 1)
        do_sqrt(coef * 10, shift, exp, ctx)
    end
  end

  def sqrt(num) do
    sqrt(decimal(num))
  end

  # A coefficient of at most 2^53 is an exact double, so `:math.sqrt/1` returns
  # the root of an exact square exactly, and the scaled operand is a square
  # exactly when the coefficient is. Such a root needs no scaling and is the
  # coefficient the scaled calculation ends up with. Otherwise the estimate
  # scaled by 10^shift seeds the integer iteration from above, as
  # `sqrt_seed/2` does, without converting the scaled operand to a float: the
  # estimate, the power of ten and their product are off by a few ULPs at
  # most, far below the 1e-12 margin. A shift within `float_pow10/1`'s table
  # keeps the scaled estimate inside the double range; a larger one goes back
  # to `sqrt_seed/2`.
  defp do_sqrt(coef, shift, exp, ctx) when coef <= @power_of_2_to_53 and shift >= 0 do
    estimate = :math.sqrt(coef * 1.0)
    root = trunc(estimate)

    cond do
      root * root == coef ->
        sqrt_context(%Decimal{sign: 1, coef: root, exp: exp >>> 1}, false, ctx)

      shift <= @float_pow10_limit ->
        seed = trunc(estimate * float_pow10(shift) * 1.000000000001) + 1
        do_sqrt(coef * pow10(shift <<< 1), shift, exp, true, ctx, seed)

      true ->
        do_sqrt(coef * pow10(shift <<< 1), shift, exp, true, ctx)
    end
  end

  defp do_sqrt(coef, shift, exp, ctx) do
    if shift >= 0 do
      # shift `coef` up by `shift * 2` digits
      do_sqrt(coef * pow10(shift <<< 1), shift, exp, true, ctx)
    else
      # shift `coef` down by `shift * 2` digits
      operand = pow10(-shift <<< 1)
      do_sqrt(Kernel.div(coef, operand), shift, exp, Kernel.rem(coef, operand) === 0, ctx)
    end
  end

  defp do_sqrt(shifted_coef, shift, exp, exact, ctx) do
    do_sqrt(shifted_coef, shift, exp, exact, ctx, sqrt_seed(shifted_coef, ctx.precision))
  end

  defp do_sqrt(shifted_coef, shift, exp, exact, ctx, seed) do
    # the preferred exponent is `exp / 2` as per IEEE 754
    exp = exp >>> 1
    root = sqrt_loop(shifted_coef, seed)

    if exact and root * root === shifted_coef do
      # if the root is exact, use preferred `exp` and shift `coef` to match
      coef =
        if shift >= 0,
          do: Kernel.div(root, pow10(shift)),
          else: root * pow10(-shift)

      sqrt_context(%Decimal{sign: 1, coef: coef, exp: exp}, false, ctx)
    else
      # otherwise the calculated root is inexact (but still meets precision),
      # so use the root as `coef` and get the final exponent by shifting `exp`.
      # The true root lies strictly beyond the truncated `root` on this branch
      # (either the root itself is inexact, or an inexact down-shift dropped
      # digits from an exact one), so the sticky bit is set: without it,
      # rounding treats the guard digit as the entire discarded part, turning
      # "guard 5 with more beyond" into a false half-even tie.
      sqrt_context(%Decimal{sign: 1, coef: root, exp: exp - shift}, true, ctx)
    end
  end

  # The spec rounds a square root half even whatever the context's rounding.
  # The flags are recorded in the caller's context, which keeps its rounding.
  defp sqrt_context(num, sticky?, ctx) do
    {result, prec_signals, digits} = precision(num, nil, ctx.precision, :half_even, sticky?)
    half_even = %{ctx | rounding: :half_even}
    {result, exp_signals} = exponent_limits(result, digits, half_even, num, sticky?)
    error(merge_signals([], prec_signals, exp_signals), nil, result, ctx)
  end

  # `sqrt_loop` requires a seed at or above the true root: from an
  # over-estimate the iteration descends monotonically and stops exactly at
  # floor(√shifted_coef), while an under-estimate would satisfy the stop
  # condition immediately and be returned as a too-small root.
  #
  # A double holds the operand with at most 2^-52 relative error and
  # :math.sqrt/1 is correctly rounded, so the float estimate sits within a
  # few ULPs of the true root. Widening it by 1e-12 - orders of magnitude
  # beyond that error - and stepping past truncation guarantees a start
  # above the root, while overshooting so little that the loop settles in
  # two or three divisions instead of descending from a power of ten.
  defp sqrt_seed(shifted_coef, _precision) when shifted_coef < @float_sqrt_seed_limit do
    trunc(:math.sqrt(shifted_coef * 1.0) * 1.000000000001) + 1
  end

  # Operands too large for a double: `shift` scaled the operand so its
  # integer square root has at most `precision + 1` digits, i.e. the root is
  # below this power of ten, making it a valid seed that overshoots by less
  # than 10x.
  defp sqrt_seed(_shifted_coef, precision), do: pow10(precision + 1)

  # Babylonion method
  defp sqrt_loop(coef, guess) do
    quotient = Kernel.div(coef, guess)

    if guess <= quotient do
      guess
    else
      sqrt_loop(coef, (guess + quotient) >>> 1)
    end
  end

  @doc """
  Creates a new decimal number from an integer or a string representation.

  A decimal number will always be created exactly as specified with all digits
  kept - it will not be rounded with the context.

  A string is parsed with the limits of `parse/2`, which `opts` can override.
  An integer is taken as given, without limits, so the result may have more
  digits than the context and `to_string/2` accept. Use `cast/2` to apply the
  parse limits to an integer from untrusted input.

  ## Backus–Naur form

      sign           ::=  "+" | "-"
      digit          ::=  "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9"
      indicator      ::=  "e" | "E"
      digits         ::=  digit [digit]...
      decimal-part   ::=  digits "." [digits] | ["."] digits
      exponent-part  ::=  indicator [sign] digits
      infinity       ::=  "Infinity" | "Inf"
      nan            ::=  "NaN"
      numeric-value  ::=  decimal-part [exponent-part] | infinity
      numeric-string ::=  [sign] numeric-value | [sign] nan

  ## Floats

  See also `from_float/1`.

  ## Examples

      iex> Decimal.new(1)
      Decimal.new("1")

      iex> Decimal.new("3.14")
      Decimal.new("3.14")

      iex> Decimal.new("1.79769313486231581e308")
      Decimal.new("1.79769313486231581e308")

      iex> Decimal.new("2.22507385850720139e-308")
      Decimal.new("2.22507385850720139e-308")

      iex> Decimal.new("1.01234567890123457890123457890123456789", max_digits: 39)
      Decimal.new("1.01234567890123457890123457890123456789", max_digits: 39)
  """
  @spec new(decimal) :: t
  def new(%Decimal{sign: sign, coef: coef, exp: exp} = num)
      when sign in [1, -1] and ((is_integer(coef) and coef >= 0) or coef in [:NaN, :inf]) and
             is_integer(exp),
      do: num

  def new(int) when is_integer(int),
    do: %Decimal{sign: if(int < 0, do: -1, else: 1), coef: Kernel.abs(int)}

  def new(binary, opts \\ []) when is_binary(binary) and is_list(opts) do
    case parse(binary, opts) do
      {decimal, ""} -> decimal
      _ -> raise Error, reason: "number parsing syntax: #{inspect(binary)}"
    end
  end

  @doc """
  Creates a new decimal number from the sign, coefficient and exponent such that
  the number will be: `sign * coefficient * 10 ^ exponent`.

  A decimal number will always be created exactly as specified with all digits
  kept - it will not be rounded with the context. The parse limits do not
  apply; use `cast/2` on the result to check it against them.

  ## Examples

      iex> Decimal.new(1, 42, 0)
      Decimal.new("42")

  """
  @spec new(sign :: 1 | -1, coef :: non_neg_integer | :NaN | :inf, exp :: integer) :: t
  def new(sign, coef, exp)
      when sign in [1, -1] and ((is_integer(coef) and coef >= 0) or coef in [:NaN, :inf]) and
             is_integer(exp),
      do: %Decimal{sign: sign, coef: coef, exp: exp}

  @doc """
  Creates a new decimal number from a floating point number.

  Floating point numbers use a fixed number of binary digits to represent
  a decimal number which has inherent inaccuracy as some decimal numbers cannot
  be represented exactly in limited precision binary.

  Floating point numbers will be converted to decimal numbers with
  `:io_lib_format.fwrite_g/1`. Since this conversion is not exact and
  because of inherent inaccuracy mentioned above, we may run into counter-intuitive results:

      iex> Enum.reduce([0.1, 0.1, 0.1], &+/2)
      0.30000000000000004

      iex> Enum.reduce([Decimal.new("0.1"), Decimal.new("0.1"), Decimal.new("0.1")], &Decimal.add/2)
      Decimal.new("0.3")

  For this reason, it's recommended to build decimals with `new/1`, which is always precise, instead.

  ## Examples

      iex> Decimal.from_float(3.14)
      Decimal.new("3.14")

  """
  doc_since("1.5.0")
  @spec from_float(float) :: t
  def from_float(float) when is_float(float) do
    float
    |> float_to_shortest()
    |> shortest_to_decimal()
  end

  @doc """
  Creates a new decimal number from an integer, string, float, or existing decimal number.

  Because conversion from a floating point number is not exact, it's recommended
  to instead use `new/1` or `from_float/1` when the argument's type is certain.
  See `from_float/1`.

  ## Examples

      iex> {:ok, decimal} = Decimal.cast(3)
      iex> decimal
      Decimal.new("3")

      iex> Decimal.cast("bad")
      :error

  """
  @spec cast(term) :: {:ok, t} | :error
  # A float's shortest representation has at most 17 digits and an exponent
  # within ±324, and an integer below 10^9 in magnitude has at most nine
  # digits, so both always fit the default parse limits.
  def cast(term) when is_float(term), do: {:ok, from_float(term)}

  def cast(term)
      when is_integer(term) and term > -1_000_000_000 and term < 1_000_000_000,
      do: {:ok, new(term)}

  def cast(term), do: cast_with_limits(term, @default_parse_limits)

  @doc """
  Creates a new decimal number from an integer, string, float, or existing decimal
  number with parsing limits.

  Options are the same as `parse/2`.
  """
  doc_since("2.4.0")
  @spec cast(term, [parse_option]) :: {:ok, t} | :error
  def cast(term, opts) when is_list(opts) do
    cast_with_limits(term, parse_limits!(opts))
  end

  defp cast_with_limits(term, limits) do
    cond do
      is_integer(term) ->
        decimal = Decimal.new(term)
        if decimal_within_limits?(decimal, limits), do: {:ok, decimal}, else: :error

      match?(%Decimal{}, term) ->
        if decimal_within_limits?(term, limits), do: {:ok, term}, else: :error

      is_float(term) ->
        decimal = from_float(term)
        if decimal_within_limits?(decimal, limits), do: {:ok, decimal}, else: :error

      is_binary(term) ->
        case parse_with_limits(term, limits) do
          {decimal, ""} -> {:ok, decimal}
          _ -> :error
        end

      true ->
        :error
    end
  end

  @doc """
  Parses a binary into a decimal.

  If successful, returns a tuple in the form of `{decimal, remainder_of_binary}`,
  otherwise `:error`.

  Inputs whose digit count or exponent magnitude exceed the default limits
  (`#{@default_max_digits}` digits, `#{@default_max_exponent}` absolute
  exponent) return `:error`. Use `parse/2` to override the limits.

  ## Examples

      iex> Decimal.parse("3.14")
      {%Decimal{coef: 314, exp: -2, sign: 1}, ""}

      iex> Decimal.parse("3.14.15")
      {%Decimal{coef: 314, exp: -2, sign: 1}, ".15"}

      iex> Decimal.parse("-1.1e3")
      {%Decimal{coef: 11, exp: 2, sign: -1}, ""}

      iex> Decimal.parse("bad")
      :error

  """
  @spec parse(binary()) :: {t(), binary()} | :error
  def parse(binary) when is_binary(binary) do
    parse_with_limits(binary, @default_parse_limits)
  end

  @doc """
  Parses a binary into a decimal with explicit limits.

  The following options are supported:

    * `:max_digits` - maximum number of significant decimal digits in the parsed
      coefficient. Leading zeros are not counted. Trailing zeros are, unless they
      end an integer written without a fraction, where they count toward the
      exponent. Defaults to `#{@default_max_digits}`. Pass `:infinity` to disable.
    * `:max_exponent` - maximum absolute value of the parsed decimal exponent,
      after fractional digits are accounted for. Defaults to
      `#{@default_max_exponent}`. Pass `:infinity` to disable.

  Returns `:error` when a parsed number exceeds the configured limits.
  """
  doc_since("2.4.0")
  @spec parse(binary(), [parse_option]) :: {t(), binary()} | :error
  def parse(binary, opts) when is_binary(binary) and is_list(opts) do
    parse_with_limits(binary, parse_limits!(opts))
  end

  defp parse_with_limits(binary, limits) do
    case binary do
      "+" <> rest ->
        parse_unsign(rest, limits)

      "-" <> rest ->
        case parse_unsign(rest, limits) do
          {%Decimal{} = num, rest} -> {%{num | sign: -1}, rest}
          :error -> :error
        end

      binary ->
        parse_unsign(binary, limits)
    end
  end

  @doc """
  Converts given number to its string representation.

  Output is bounded to `#{@default_to_string_max_digits}` digit characters by
  default; pass options via `to_string/3` to override. `:scientific` is compact
  for large positive exponents and rarely hits the limit; `:normal` and `:xsd`
  expand proportional to the exponent and will raise `ArgumentError` when the
  limit would be exceeded.

  ## Options

    * `:scientific` - number converted to scientific notation.
    * `:normal` - number converted without a exponent.
    * `:xsd` - number converted to the [canonical XSD representation](https://www.w3.org/TR/xmlschema-2/#decimal).
    * `:raw` - number converted to its raw, internal format.

  ## Examples

      iex> Decimal.to_string(Decimal.new("1.00"))
      "1.00"

      iex> Decimal.to_string(Decimal.new("123e1"), :scientific)
      "1.23E+3"

      iex> Decimal.to_string(Decimal.new("42.42"), :normal)
      "42.42"

      iex> Decimal.to_string(Decimal.new("1.00"), :xsd)
      "1.0"

      iex> Decimal.to_string(Decimal.new("4321.768"), :raw)
      "4321768E-3"

  """
  @spec to_string(t, :scientific | :normal | :xsd | :raw) :: String.t()
  def to_string(num, type \\ :scientific)

  def to_string(%Decimal{} = num, type)
      when type in [:scientific, :normal, :xsd, :raw] do
    check_to_string_max_digits!(num, type, @default_to_string_max_digits)
    do_to_string(num, type)
  end

  defp do_to_string(%Decimal{sign: sign, coef: :NaN}, _type) do
    if sign == 1, do: "NaN", else: "-NaN"
  end

  defp do_to_string(%Decimal{sign: sign, coef: :inf}, _type) do
    if sign == 1, do: "Infinity", else: "-Infinity"
  end

  defp do_to_string(%Decimal{sign: sign, coef: coef, exp: exp}, :normal) do
    digits = integer_to_decimal_binary(coef)
    length = byte_size(digits)

    iodata =
      if exp >= 0 do
        [digits, zeroes(exp)]
      else
        diff = length + exp

        if diff > 0 do
          [binary_part(digits, 0, diff), ?., binary_part(digits, diff, length - diff)]
        else
          ["0.", zeroes(-diff), digits]
        end
      end

    iodata = if sign == -1, do: [?-, iodata], else: iodata
    IO.iodata_to_binary(iodata)
  end

  defp do_to_string(%Decimal{sign: sign, coef: coef, exp: exp}, :scientific) do
    digits = integer_to_decimal_binary(coef)
    length = byte_size(digits)
    adjusted = exp + length - 1

    iodata =
      cond do
        exp == 0 ->
          digits

        exp < 0 and adjusted >= -6 ->
          abs_exp = Kernel.abs(exp)
          diff = -length + abs_exp + 1

          if diff > 0 do
            ["0.", zeroes(diff - 1), digits]
          else
            split = length + exp
            [binary_part(digits, 0, split), ?., binary_part(digits, split, length - split)]
          end

        true ->
          mantissa =
            if length > 1 do
              [binary_part(digits, 0, 1), ?., binary_part(digits, 1, length - 1)]
            else
              digits
            end

          exp_sign = if exp >= 0, do: ?+, else: []
          [mantissa, ?E, exp_sign, :erlang.integer_to_binary(adjusted)]
      end

    iodata = if sign == -1, do: [?-, iodata], else: iodata
    IO.iodata_to_binary(iodata)
  end

  defp do_to_string(%Decimal{sign: sign, coef: coef, exp: exp}, :raw) do
    str = integer_to_decimal_binary(coef)
    str = if sign == -1, do: [?- | str], else: str
    str = if exp != 0, do: [str, "E", :erlang.integer_to_binary(exp)], else: str

    IO.iodata_to_binary(str)
  end

  defp do_to_string(%Decimal{} = decimal, :xsd) do
    decimal |> canonical_xsd() |> do_to_string(:normal)
  end

  defp zeroes(0), do: ""
  defp zeroes(count), do: :binary.copy("0", count)

  defp integer_to_decimal_binary(int) when int < @decimal_conversion_direct_limit do
    :erlang.integer_to_binary(int)
  end

  defp integer_to_decimal_binary(int) do
    digits = integer_decimal_digit_count(int)
    int |> integer_to_decimal_iodata(digits, false) |> IO.iodata_to_binary()
  end

  defp integer_to_decimal_iodata(int, digits, pad?)
       when digits <= @decimal_conversion_leaf_digits do
    binary = :erlang.integer_to_binary(int)

    if pad? do
      [zeroes(digits - byte_size(binary)), binary]
    else
      binary
    end
  end

  defp integer_to_decimal_iodata(int, digits, pad?) do
    low_digits = Kernel.div(digits, 2)
    high_digits = digits - low_digits
    base = pow10(low_digits)
    high = Kernel.div(int, base)
    low = Kernel.rem(int, base)

    [
      integer_to_decimal_iodata(high, high_digits, pad?),
      integer_to_decimal_iodata(low, low_digits, true)
    ]
  end

  defp integer_decimal_digit_count(int) do
    digits = Kernel.div((bit_length(int) - 1) * @log10_2_num, @log10_2_den) + 1
    integer_decimal_digit_count(int, digits)
  end

  defp integer_decimal_digit_count(int, digits) do
    cond do
      int >= pow10(digits) ->
        integer_decimal_digit_count(int, digits + 1)

      digits > 1 and int < pow10(digits - 1) ->
        integer_decimal_digit_count(int, digits - 1)

      true ->
        digits
    end
  end

  # Index of the most significant set bit of a positive integer. The VM has no
  # BIF for it, so go through the integer's shortest big-endian encoding.
  defp bit_length(int) do
    <<byte, rest::bits>> = :binary.encode_unsigned(int)
    bit_size(rest) + byte_bit_length(byte)
  end

  @compile {:inline, byte_bit_length: 1}
  defp byte_bit_length(byte) when byte >= 128, do: 8
  defp byte_bit_length(byte) when byte >= 64, do: 7
  defp byte_bit_length(byte) when byte >= 32, do: 6
  defp byte_bit_length(byte) when byte >= 16, do: 5
  defp byte_bit_length(byte) when byte >= 8, do: 4
  defp byte_bit_length(byte) when byte >= 4, do: 3
  defp byte_bit_length(byte) when byte >= 2, do: 2
  defp byte_bit_length(_byte), do: 1

  @doc """
  Converts given number to its string representation with explicit limits.

  The following options are supported:

    * `:max_digits` - maximum number of digit characters in the output. Sign,
      decimal point, and exponent markers are not counted. Defaults to
      `#{@default_to_string_max_digits}`. Pass `:infinity` to disable.

  Raises `ArgumentError` when the configured limit would be exceeded.
  """
  doc_since("2.4.0")
  @spec to_string(t, :scientific | :normal | :xsd | :raw, [to_string_option]) :: String.t()
  def to_string(%Decimal{} = num, type, opts)
      when is_list(opts) and type in [:scientific, :normal, :xsd, :raw] do
    max_digits =
      limit!(:max_digits, Keyword.get(opts, :max_digits, @default_to_string_max_digits))

    check_to_string_max_digits!(num, type, max_digits)
    do_to_string(num, type)
  end

  defp canonical_xsd(%Decimal{coef: 0} = decimal), do: %{decimal | exp: -1}

  defp canonical_xsd(%Decimal{coef: coef, exp: exp} = decimal)
       when exp < 0 and Kernel.rem(coef, 10) != 0 do
    decimal
  end

  defp canonical_xsd(%Decimal{sign: sign, coef: coef, exp: exp}) do
    {coef, exp} = strip_trailing_zeros(coef, exp)

    if exp >= 0 do
      %Decimal{sign: sign, coef: coef * pow10(exp + 1), exp: -1}
    else
      %Decimal{sign: sign, coef: coef, exp: exp}
    end
  end

  defp check_to_string_max_digits!(_num, _type, :infinity), do: :ok

  defp check_to_string_max_digits!(num, type, max_digits) do
    digits = to_string_digit_count(num, type)

    if digits > max_digits do
      raise ArgumentError,
            "#{inspect(type)} representation requires #{digits} digits, " <>
              "but the configured maximum is #{max_digits}"
    end
  end

  defp to_string_digit_count(%Decimal{coef: coef}, _type) when coef in [:NaN, :inf], do: 0

  defp to_string_digit_count(%Decimal{coef: coef, exp: exp}, :normal),
    do: normal_digit_count(coef_length(coef), exp)

  defp to_string_digit_count(%Decimal{coef: coef, exp: exp}, :xsd),
    do: xsd_digit_count(coef, exp)

  defp to_string_digit_count(%Decimal{coef: coef, exp: exp}, :raw) do
    digits = coef_length(coef)
    if exp == 0, do: digits, else: digits + integer_digit_count(exp)
  end

  defp to_string_digit_count(%Decimal{coef: coef, exp: exp}, :scientific) do
    digits = coef_length(coef)
    adjusted = exp + digits - 1

    cond do
      exp == 0 -> digits
      exp < 0 and adjusted >= -6 -> normal_digit_count(digits, exp)
      true -> digits + integer_digit_count(adjusted)
    end
  end

  defp normal_digit_count(digits, exp) do
    if exp >= 0 do
      digits + exp
    else
      diff = digits + exp

      if diff > 0 do
        digits
      else
        1 - diff + digits
      end
    end
  end

  defp xsd_digit_count(0, _exp), do: 2

  defp xsd_digit_count(coef, exp) when exp >= 0, do: coef_length(coef) + exp + 1

  defp xsd_digit_count(coef, exp) do
    {coef, exp} = strip_trailing_zeros(coef, exp)
    digits = coef_length(coef)

    if exp >= 0 do
      digits + exp + 1
    else
      normal_digit_count(digits, exp)
    end
  end

  defp integer_digit_count(int), do: int |> Kernel.abs() |> coef_length()

  @doc """
  Returns the decimal represented as an integer.

  Raises when loss of precision will occur, or when the decimal is NaN or
  ±Infinity.

  ## Examples

      iex> Decimal.to_integer(Decimal.new("42"))
      42

      iex> Decimal.to_integer(Decimal.new("1.00"))
      1

      iex> Decimal.to_integer(Decimal.new("1.10"))
      ** (ArgumentError) cannot convert Decimal.new("1.1") without losing precision. Use Decimal.round/3 first.

      iex> Decimal.to_integer(Decimal.new("Infinity"))
      ** (ArgumentError) Decimal.new("Infinity") cannot be converted to integer

  """
  @spec to_integer(t) :: integer
  # A zero is 0 whatever its exponent, which `new/3`, or `round/3` under a
  # context without exponent limits, can make arbitrarily large, so it must not
  # reach `pow10(exp)`.
  def to_integer(%Decimal{coef: 0}), do: 0

  def to_integer(%Decimal{sign: sign, coef: coef, exp: 0})
      when is_integer(coef),
      do: sign * coef

  def to_integer(%Decimal{sign: sign, coef: coef, exp: exp})
      when is_integer(coef) and exp > 0,
      do: sign * coef * pow10(exp)

  def to_integer(%Decimal{sign: sign, coef: coef, exp: exp})
      when is_integer(coef) and exp < 0 do
    {coef, exp} = strip_trailing_zeros(coef, exp)

    if exp >= 0 do
      sign * coef * pow10(exp)
    else
      normalized = %Decimal{sign: sign, coef: coef, exp: exp}

      raise ArgumentError,
            "cannot convert #{inspect(normalized)} without losing precision. Use Decimal.round/3 first."
    end
  end

  def to_integer(%Decimal{} = decimal) do
    raise ArgumentError, "#{inspect(decimal)} cannot be converted to integer"
  end

  @doc """
  Returns the decimal converted to a float.

  The returned float may have lower precision than the decimal.

  Raises if the decimal cannot be converted to a float.

  ## Examples

      iex> Decimal.to_float(Decimal.new("1.5"))
      1.5

      iex> Decimal.to_float(Decimal.new("-1.79769313486231581e308"))
      ** (Decimal.Error) : negative number smaller than DBL_MAX: Decimal.new("-1.79769313486231581E+308")

      iex> Decimal.to_float(Decimal.new("-1.79769313486231581e308"))
      ** (Decimal.Error) : negative number smaller than DBL_MAX: Decimal.new("-1.79769313486231581E+308")

      iex> Decimal.to_float(Decimal.new("2.22507385850720139e-308"))
      ** (Decimal.Error) : number smaller than DBL_MIN: Decimal.new("2.22507385850720139E-308")

      iex> Decimal.to_float(Decimal.new("-2.22507385850720139e-308"))
      ** (Decimal.Error): negative number bigger than DBL_MIN: Decimal.new(\"-2.22507385850720139E-308\")

      iex> Decimal.to_float(Decimal.new("inf"))
      ** (ArgumentError) Decimal.new("Infinity") cannot be converted to float

  """
  @spec to_float(t) :: float
  # A zero converts to 0.0 whatever its exponent, without the `ratio/2` power
  # of ten, since `new/3`, or `round/3` under a context without exponent
  # limits, can make that exponent arbitrarily large.
  def to_float(%Decimal{sign: 1, coef: 0}), do: 0.0
  def to_float(%Decimal{sign: -1, coef: 0}), do: -0.0

  # A coefficient of at most 2^53 and a power of ten of at most 10^22 are both
  # exact doubles, so a single IEEE multiplication or division rounds the exact
  # value once, to nearest with ties to even, as the conversion below does.
  def to_float(%Decimal{sign: sign, coef: coef, exp: exp})
      when is_integer(coef) and coef > 0 and coef <= @power_of_2_to_53 and exp >= -22 and
             exp <= 22 do
    float = if exp >= 0, do: coef * float_pow10(exp), else: coef / float_pow10(-exp)
    if sign == -1, do: -float, else: float
  end

  def to_float(%Decimal{coef: coef} = decimal) when is_integer(coef) do
    %Decimal{sign: sign, coef: coef, exp: exp} = check_dbl_min_max(decimal)
    # Convert back to float without loss
    # http://www.exploringbinary.com/correct-decimal-to-floating-point-using-big-integers/
    {num, den} = ratio(coef, exp)

    boundary = den <<< 52

    cond do
      num == 0 ->
        0.0

      num >= boundary ->
        {den, exp} = scale_down(num, boundary, 52)
        decimal_to_float(sign, num, den, exp)

      true ->
        {num, exp} = scale_up(num, boundary, 52)
        decimal_to_float(sign, num, den, exp)
    end
  end

  def to_float(%Decimal{} = decimal) do
    raise ArgumentError, "#{inspect(decimal)} cannot be converted to float"
  end

  @doc """
  Returns the scale of the decimal.

  A decimal's scale is the number of digits after the decimal point. This
  includes trailing zeros; see `normalize/1` to remove them.

  ## Examples

      iex> Decimal.scale(Decimal.new("42"))
      0

      iex> Decimal.scale(Decimal.new(1, 2, 26))
      0

      iex> Decimal.scale(Decimal.new("99.12345"))
      5

      iex> Decimal.scale(Decimal.new("1.50"))
      2
  """
  @spec scale(t) :: non_neg_integer()
  def scale(%Decimal{exp: exp}), do: Kernel.max(0, -exp)

  # Shifts `num` up until it reaches `den`, so that dividing the two yields the
  # 53 bits of a double's significand. The distance is the difference of the
  # bit lengths, which lands within one bit, so a single comparison finishes
  # it.
  defp scale_up(num, den, exp) when num >= den, do: {num, exp}

  defp scale_up(num, den, exp) do
    shift = bit_length(den) - bit_length(num)
    scaled = num <<< shift

    if scaled >= den do
      {scaled, exp - shift}
    else
      {scaled <<< 1, exp - shift - 1}
    end
  end

  # The other direction: `den` grows until `num < 2 * den`. The caller passes it
  # pre-multiplied by 2^52, which the result gives back. Landing one bit past
  # the target means undoing that bit, hence the extra shift in the first
  # branch.
  defp scale_down(num, den, exp) do
    shift = Kernel.max(bit_length(num) - bit_length(den), 1)
    scaled = den <<< shift

    if scaled > num do
      {scaled >>> 53, exp + shift - 1}
    else
      {scaled >>> 52, exp + shift}
    end
  end

  defp decimal_to_float(sign, num, den, exp) do
    quo = Kernel.div(num, den)
    rem = Kernel.rem(num, den)

    # Compare the doubled remainder so halving `den` cannot floor: with an
    # exact division (`rem` 0) against `den` of 1, `den >>> 1` would be 0 and
    # the exact quotient would fall through to the ties-to-even clause,
    # rounding odd 53-bit significands away by one ULP.
    tmp =
      case rem <<< 1 do
        rem2 when rem2 > den -> quo + 1
        rem2 when rem2 < den -> quo
        _ when (quo &&& 1) === 1 -> quo + 1
        _ -> quo
      end

    sign = if sign == -1, do: 1, else: 0
    tmp = tmp - @power_of_2_to_52
    exp = if tmp < @power_of_2_to_52, do: exp, else: exp + 1
    <<tmp::float>> = <<sign::size(1), exp + 1023::size(11), tmp::size(52)>>
    tmp
  end

  @doc """
  Returns `true` when the given `decimal` has no significant digits after the decimal point.

  ## Examples

      iex> Decimal.integer?("1.00")
      true

      iex> Decimal.integer?("1.10")
      false

  """
  doc_since("2.0.0")
  @spec integer?(decimal()) :: boolean
  def integer?(%Decimal{coef: :NaN}), do: false
  def integer?(%Decimal{coef: :inf}), do: false
  def integer?(%Decimal{coef: 0}), do: true
  def integer?(%Decimal{exp: exp}) when exp >= 0, do: true
  def integer?(%Decimal{coef: coef, exp: exp}), do: trailing_zeros_at_least?(coef, -exp)
  def integer?(num), do: integer?(decimal(num))

  defp trailing_zeros_at_least?(_coef, 0), do: true

  defp trailing_zeros_at_least?(coef, n) when n >= @normalize_chunk do
    case Kernel.rem(coef, @normalize_chunk_pow) do
      0 ->
        trailing_zeros_at_least?(Kernel.div(coef, @normalize_chunk_pow), n - @normalize_chunk)

      _ ->
        false
    end
  end

  defp trailing_zeros_at_least?(coef, n) do
    Kernel.rem(coef, pow10(n)) == 0
  end

  ## ARITHMETIC ##

  defp add_coefs(sign1, coef1, sign2, coef2, exp, ctx) do
    coef = sign1 * coef1 + sign2 * coef2
    sign = add_sign(sign1, sign2, coef, ctx)
    context(%Decimal{sign: sign, coef: Kernel.abs(coef), exp: exp}, [], false, ctx)
  end

  defp add_align(coef1, exp1, coef2, exp2) when exp1 == exp2, do: {coef1, coef2}

  defp add_align(coef1, exp1, coef2, exp2) when exp1 > exp2,
    do: {coef1 * pow10(exp1 - exp2), coef2}

  defp add_align(coef1, exp1, coef2, exp2) when exp1 < exp2,
    do: {coef1, coef2 * pow10(exp2 - exp1)}

  defp add_zero(%Decimal{coef: 0, exp: zero_exp}, %Decimal{} = num, ctx) do
    %Decimal{sign: sign, coef: coef, exp: exp} = num

    cond do
      zero_exp >= exp ->
        context(num, [], false, ctx)

      exp - zero_exp > ctx.precision + 2 ->
        add_bounded_zero(num, ctx)

      true ->
        context(
          %Decimal{sign: sign, coef: coef * pow10(exp - zero_exp), exp: zero_exp},
          [],
          false,
          ctx
        )
    end
  end

  defp add_bounded_zero(%Decimal{} = num, ctx) do
    work_digits = ctx.precision + 2
    base_exp = Kernel.min(num.exp, adjust_exp(num) - work_digits + 1)
    {coef, false} = add_scale_to_base(num.coef, num.exp, base_exp)
    context(%Decimal{sign: num.sign, coef: coef, exp: base_exp}, [], false, ctx)
  end

  defp add_bounded?(%Decimal{} = num1, %Decimal{} = num2, ctx) do
    Kernel.abs(adjust_exp(num1) - adjust_exp(num2)) > ctx.precision + 2
  end

  # Bounded addition for operands whose exponent gap exceeds `precision + 2`.
  # Aligning at the smaller exponent would materialize coefficients with
  # `gap` extra digits, which is unbounded for hostile input.
  #
  # Instead, scale both operands to a shared `base_exp` chosen `precision + 2`
  # digits below the larger operand's adjusted exponent. Digits below
  # `base_exp` are dropped, and any non-zero digits dropped from the smaller
  # operand are remembered as a sticky bit. `precision/4` then sees the same
  # guard, round, and sticky information it would have seen from the
  # full-precision sum, so rounding (including half-even tie-breaking and
  # subtractive cancellation toward zero in `add_sticky/3`) matches the
  # unbounded result.
  defp add_bounded(%Decimal{} = num1, %Decimal{} = num2, ctx) do
    {high, low} = add_bounded_order(num1, num2)

    work_digits = ctx.precision + 2
    base_exp = Kernel.min(high.exp, adjust_exp(high) - work_digits + 1)

    {high_coef, false} = add_scale_to_base(high.coef, high.exp, base_exp)
    {low_coef, low_sticky?} = add_scale_to_base(low.coef, low.exp, base_exp)

    sum = high.sign * high_coef + low.sign * low_coef
    {sum, sticky?} = add_sticky(sum, low.sign, low_sticky?)
    sign = add_sign(num1.sign, num2.sign, sum, ctx)

    context(%Decimal{sign: sign, coef: Kernel.abs(sum), exp: base_exp}, [], sticky?, ctx)
  end

  defp add_bounded_order(%Decimal{coef: 0} = num1, %Decimal{} = num2), do: {num2, num1}
  defp add_bounded_order(%Decimal{} = num1, %Decimal{coef: 0} = num2), do: {num1, num2}

  defp add_bounded_order(%Decimal{} = num1, %Decimal{} = num2) do
    if adjust_exp(num1) >= adjust_exp(num2) do
      {num1, num2}
    else
      {num2, num1}
    end
  end

  defp add_scale_to_base(0, _exp, _base_exp), do: {0, false}

  defp add_scale_to_base(coef, exp, base_exp) when exp >= base_exp do
    {coef * pow10(exp - base_exp), false}
  end

  defp add_scale_to_base(coef, exp, base_exp) do
    drop = base_exp - exp

    if drop >= coef_length(coef) do
      {0, true}
    else
      divisor = pow10(drop)
      {Kernel.div(coef, divisor), Kernel.rem(coef, divisor) != 0}
    end
  end

  defp add_sticky(sum, _tail_sign, false), do: {sum, false}

  defp add_sticky(sum, tail_sign, true) do
    sum_sign = integer_sign(sum)

    cond do
      sum_sign == 0 -> {tail_sign, true}
      sum_sign == tail_sign -> {sum, true}
      true -> {sum - sum_sign, true}
    end
  end

  defp integer_sign(int) when int > 0, do: 1
  defp integer_sign(int) when int < 0, do: -1
  defp integer_sign(_int), do: 0

  defp add_sign(sign1, sign2, coef, ctx) do
    cond do
      coef > 0 -> 1
      coef < 0 -> -1
      sign1 == -1 and sign2 == -1 -> -1
      sign1 != sign2 and ctx.rounding == :floor -> -1
      true -> 1
    end
  end

  # Aligns the operands so that `coef2 <= coef1 < 10 * coef2`, computing the
  # shift from the digit counts instead of one power of ten at a time.
  # `adjust` is the net number of powers of ten applied to `coef1` relative
  # to `coef2`.
  defp div_adjust(coef1, coef2) do
    div_adjust(coef1, coef_length(coef1), coef2, coef_length(coef2))
  end

  defp div_adjust(coef1, length1, coef2, length2) do
    shift = length2 - length1

    {coef1, coef2} =
      if shift >= 0 do
        {coef1 * pow10(shift), coef2}
      else
        {coef1, coef2 * pow10(-shift)}
      end

    if coef1 < coef2 do
      {coef1 * 10, coef2, shift + 1}
    else
      {coef1, coef2, shift}
    end
  end

  # Computes `precision + 1` quotient digits with a single native division:
  # given `coef2 <= coef1 < 10 * coef2`, the scaled quotient always has
  # exactly `precision + 1` digits. An exact quotient strips the trailing
  # zeros the scaling introduced, but never below a non-negative final
  # adjust, and only when a non-negative adjust is reachable at all. An exact
  # quotient whose adjust stays negative keeps all `precision + 1` digits,
  # and rounding them to the precision signals what it drops.
  #
  # The same invariant pins the quotient's digit count to `precision + 1`, so
  # it is returned for rounding to use instead of counting the digits of a
  # number just produced. Stripping trailing zeros changes that length, so the
  # exact branch reports `nil` and its digits are counted as before.
  defp div_calc(coef1, coef2, adjust, precision) do
    scaled = coef1 * pow10(precision)
    coef = Kernel.div(scaled, coef2)
    rem = Kernel.rem(scaled, coef2)

    cond do
      rem != 0 ->
        # A nonzero remainder is the sticky bit, and precision/5 signals
        # :inexact whenever it is set, so the result is always inexact here
        # regardless of the remainder's shape.
        {coef, adjust + precision, rem, [:inexact, :rounded], precision + 1}

      adjust + precision < 0 ->
        {coef, adjust + precision, 0, [], precision + 1}

      true ->
        {stripped, zeros} = strip_trailing_zeros(coef, 0)
        strip = Kernel.min(zeros, adjust + precision)
        {stripped * pow10(zeros - strip), adjust + precision - strip, 0, [], nil}
    end
  end

  # `:zero` when the dividend's magnitude is below the divisor's, which leaves
  # the callers to give the zero quotient its exponent.
  defp integer_division(_div_sign, 0, _exp1, _coef2, _exp2, _precision), do: :zero

  # With equal exponents a dividend below the divisor is a zero quotient,
  # however many digits the coefficients have.
  defp integer_division(_div_sign, coef1, exp, coef2, exp, _precision) when coef1 < coef2,
    do: :zero

  # With equal exponents the quotient is the coefficients' integer quotient,
  # and coefficients below 10^9 keep it below 10^9: one native division gives
  # it, and only a precision below 9 can find it too large.
  defp integer_division(div_sign, coef1, exp, coef2, exp, precision)
       when coef1 < 1_000_000_000 and coef2 < 1_000_000_000 do
    coef = Kernel.div(coef1, coef2)

    cond do
      coef == 0 -> :zero
      precision < 9 and coef >= pow10(precision) -> integer_division_error()
      true -> {:ok, %Decimal{sign: div_sign, coef: coef, exp: 0}}
    end
  end

  defp integer_division(div_sign, coef1, exp1, coef2, exp2, precision) do
    length1 = coef_length(coef1)
    length2 = coef_length(coef2)
    # The quotient lies between 10^(gap - 1) and 10^(gap + 1), so a negative
    # gap means a zero quotient and a gap above `precision + 1` one that is
    # too large, both decided before either coefficient is scaled by the
    # difference in their lengths.
    gap = exp1 + length1 - (exp2 + length2)

    cond do
      gap < 0 ->
        :zero

      gap > precision + 1 ->
        integer_division_error()

      true ->
        {coef1, coef2, adjust} = div_adjust(coef1, length1, coef2, length2)
        # The quotient has exactly `exp1 - exp2 - adjust + 1` digits, so it
        # can be rejected as too large from digit counts alone, before the
        # quotient is materialized. No digits at all means it is below one.
        digits = exp1 - exp2 - adjust + 1

        cond do
          digits <= 0 ->
            :zero

          digits > precision + 1 ->
            integer_division_error()

          true ->
            coef = Kernel.div(coef1 * pow10(digits - 1), coef2)

            if coef >= pow10(precision) do
              integer_division_error()
            else
              {:ok, %Decimal{sign: div_sign, coef: coef, exp: 0}}
            end
        end
    end
  end

  defp integer_division_error do
    {
      :error,
      :invalid_operation,
      "integer division impossible, quotient too large",
      %Decimal{coef: :NaN}
    }
  end

  # The remainder is computed exactly: routing `num2 * quotient` through the
  # public operations would round the product to the context precision before
  # the subtraction, and a rounded product can cancel the true remainder
  # entirely (for 34-digit operands the rounded product may equal `num1`).
  # Only the final remainder goes through the context, like any result. The
  # intermediates stay input-proportional: `integer_division/6` caps the
  # quotient at `precision` digits, which also bounds the exponent gap
  # the alignment bridges.
  #
  # The quotient is floor(|num1| / |num2|), so the difference is non-negative
  # and the remainder carries the dividend's sign - also when the remainder
  # is zero, as IEEE 754 defines it. `signals` are recorded along with the
  # remainder's own.
  defp exact_rem(%Decimal{} = num1, %Decimal{} = num2, %Decimal{coef: qcoef}, signals, ctx) do
    %Decimal{sign: sign1, coef: coef1, exp: exp1} = num1
    %Decimal{coef: coef2, exp: exp2} = num2

    {coef1, prod} = add_align(coef1, exp1, coef2 * qcoef, exp2)

    context(
      %Decimal{sign: sign1, coef: coef1 - prod, exp: Kernel.min(exp1, exp2)},
      signals,
      false,
      ctx
    )
  end

  # With a zero quotient the remainder is the dividend, at the smaller of the
  # two exponents like every other remainder. The dividend is below the
  # divisor, so scaled to the divisor's exponent its coefficient is below the
  # divisor's.
  defp zero_quotient_rem(%Decimal{coef: coef1, exp: exp1} = num1, %Decimal{exp: exp2}, ctx)
       when exp1 > exp2 do
    coef = if coef1 == 0, do: 0, else: coef1 * pow10(exp1 - exp2)
    context(%Decimal{num1 | coef: coef, exp: exp2}, [], false, ctx)
  end

  defp zero_quotient_rem(num1, _num2, ctx), do: context(num1, [], false, ctx)

  defp strip_trailing_zeros(coef, exp) when coef >= @normalize_chunk_pow do
    case Kernel.rem(coef, @normalize_chunk_pow) do
      0 ->
        strip_trailing_zeros(Kernel.div(coef, @normalize_chunk_pow), exp + @normalize_chunk)

      _ ->
        strip_trailing_zeros_one(coef, exp)
    end
  end

  defp strip_trailing_zeros(coef, exp), do: strip_trailing_zeros_one(coef, exp)

  defp strip_trailing_zeros_one(0, _exp), do: {0, 0}

  defp strip_trailing_zeros_one(coef, exp) when Kernel.rem(coef, 10) == 0 do
    strip_trailing_zeros_one(Kernel.div(coef, 10), exp + 1)
  end

  defp strip_trailing_zeros_one(coef, exp), do: {coef, exp}

  defp ratio(coef, exp) when exp >= 0, do: {coef * pow10(exp), 1}
  defp ratio(coef, exp) when exp < 0, do: {coef, pow10(-exp)}

  Enum.reduce(0..104, 1, fn int, acc ->
    defp pow10(unquote(int)), do: unquote(acc)
    acc * 10
  end)

  Enum.reduce(0..@float_pow10_limit, 1, fn int, acc ->
    defp float_pow10(unquote(int)), do: unquote(:erlang.float(acc))
    acc * 10
  end)

  # Binary powering (square-and-multiply): O(log n) multiplications instead
  # of a linear chain that repeatedly multiplies an ever-growing bignum.
  defp pow10(num) when num > 104 do
    half = pow10(num >>> 1)
    square = half * half

    if (num &&& 1) == 1 do
      square * 10
    else
      square
    end
  end

  ## ROUNDING ##

  # `round/3` checks that the result has at most `precision` digits before
  # calling this, so padding is bounded by the precision, and `drop_digits/3`
  # drops any number of digits without a power of ten that size. Returns the
  # signals for the context to merge, `:inexact` and `:rounded` when a
  # discarded digit is nonzero, and the result's digit count when it is known.
  defp do_round(sign, coef, exp, target_exp, rounding) do
    cond do
      exp == target_exp ->
        {%Decimal{sign: sign, coef: coef, exp: exp}, [], nil}

      exp > target_exp ->
        shift = exp - target_exp
        value = %Decimal{sign: sign, coef: coef * pow10(shift), exp: target_exp}
        {value, [], coef_length(coef) + shift}

      true ->
        {signif, guard, rest?} = drop_digits(coef, target_exp - exp, false)

        signif =
          if increment?(rounding, sign, signif, guard, rest?),
            do: signif + 1,
            else: signif

        signals = if guard != 0 or rest?, do: [:inexact, :rounded], else: []
        {%Decimal{sign: sign, coef: signif, exp: target_exp}, signals, nil}
    end
  end

  # The result's digit count comes back too, since the caller needs it for the
  # exponent limits and it is known here either way.
  defp precision(%Decimal{coef: :NaN} = num, _digits, _precision, _rounding, _sticky?) do
    {num, [], 0}
  end

  defp precision(%Decimal{coef: :inf} = num, _digits, _precision, _rounding, _sticky?) do
    {num, [], 0}
  end

  defp precision(
         %Decimal{sign: sign, coef: coef, exp: exp} = num,
         digits,
         precision,
         rounding,
         sticky?
       ) do
    num_digits = digits || coef_length(coef)

    cond do
      num_digits > precision ->
        do_precision(sign, coef, num_digits, exp, precision, rounding, sticky?)

      sticky? ->
        do_precision(sign, coef, num_digits, exp, num_digits, rounding, sticky?)

      true ->
        {num, [], num_digits}
    end
  end

  defp do_precision(sign, coef, num_digits, exp, precision, rounding, sticky?) do
    precision = Kernel.min(num_digits, precision)
    drop = num_digits - precision
    {signif, guard, rest?} = split_digits(coef, drop, sticky?)

    signif =
      if increment?(rounding, sign, signif, guard, rest?),
        do: signif + 1,
        else: signif

    signals = if guard != 0 or rest?, do: [:inexact, :rounded], else: [:rounded]

    # A rounding carry can lengthen the coefficient past `precision` (e.g.
    # 9 -> 10 at precision 1). Drop the trailing zero the carry introduced
    # and raise the exponent so the result keeps exactly `precision`
    # significant digits, matching the General Decimal Arithmetic spec's
    # round operation and Python's decimal.
    {signif, carry} =
      if signif == pow10(precision), do: {Kernel.div(signif, 10), 1}, else: {signif, 0}

    exp = exp + drop + carry
    dec = %Decimal{sign: sign, coef: signif, exp: exp}
    # Dropping `drop` of `num_digits` digits leaves exactly `precision` of
    # them, and the carry above restores that length when the increment
    # lengthened it.
    {dec, signals, precision}
  end

  # Splits `coef` into the leading digits that survive dropping the `drop`
  # trailing digits, the first dropped digit (the guard digit), and whether
  # anything nonzero is dropped after the guard digit (folding in the sticky
  # bit). `drop` may exceed the digit count of `coef`; the guard digit is
  # then a leading zero and all of `coef` lands in the rest.
  defp split_digits(coef, 0, sticky?), do: {coef, 0, sticky?}

  # Dropping one digit, what every division does with its guard digit, needs
  # no powers of ten at all.
  defp split_digits(coef, 1, sticky?) do
    {Kernel.div(coef, 10), Kernel.rem(coef, 10), sticky?}
  end

  defp split_digits(coef, drop, sticky?) do
    guard_pow = pow10(drop - 1)
    divisor = guard_pow * 10
    signif = Kernel.div(coef, divisor)
    remain = Kernel.rem(coef, divisor)
    guard = Kernel.div(remain, guard_pow)
    rest = Kernel.rem(remain, guard_pow)
    {signif, guard, sticky? or rest != 0}
  end

  # `guard` is the first dropped digit; `rest?` is whether any dropped digit
  # after it is nonzero, sticky bit included. With no dropped digits at all,
  # `guard` is 0 and `rest?` carries only the sticky bit.
  defp increment?(:down, _sign, _signif, _guard, _rest?), do: false

  # Round-up is away from zero, but per the General Decimal Arithmetic spec
  # an all-zero discarded part leaves the value unchanged (an exact value is
  # never rounded up). Check the discarded digits like :ceiling/:floor do.
  defp increment?(:up, _sign, _signif, guard, rest?), do: guard != 0 or rest?

  defp increment?(:ceiling, sign, _signif, guard, rest?),
    do: sign == 1 and (guard != 0 or rest?)

  defp increment?(:floor, sign, _signif, guard, rest?),
    do: sign == -1 and (guard != 0 or rest?)

  defp increment?(:half_up, _sign, _signif, guard, _rest?), do: guard >= 5

  defp increment?(:half_even, _sign, signif, 5, rest?),
    do: rest? or Kernel.rem(signif, 2) == 1

  defp increment?(:half_even, _sign, _signif, guard, _rest?), do: guard > 5

  defp increment?(:half_down, _sign, _signif, guard, rest?),
    do: guard > 5 or (guard == 5 and rest?)

  ## CONTEXT ##

  defp context(num, signals \\ []), do: context(num, signals, false)

  defp context(num, signals, sticky?), do: context(num, signals, sticky?, Context.get())

  defp context(num, signals, sticky?, %Context{} = context) do
    context(num, signals, sticky?, context, nil)
  end

  # `digits` is the coefficient's digit count when the caller already knows it,
  # `nil` when it has to be counted. A sticky bit means digits beyond the
  # coefficient, so the result is always rounded.
  defp context(num, signals, true, %Context{} = context, digits) do
    round_to_context(num, signals, true, context, digits)
  end

  # A zero without a sticky bit has no digits to round, so only the exponent
  # limits apply to it.
  defp context(%Decimal{coef: 0} = num, signals, false, %Context{} = context, _digits) do
    {result, exp_signals} = exponent_limits(num, 1, context, num, false)
    error(merge_signals(signals, [], exp_signals), nil, result, context)
  end

  # A nonzero result that fits the precision, with its adjusted exponent between
  # emin and emax, is returned unchanged with only the caller's signals, which
  # is what the clause below concludes for it after building its intermediate
  # results.
  defp context(%Decimal{coef: coef, exp: exp} = num, signals, false, %Context{} = context, digits)
       when is_integer(coef) do
    digits = digits || coef_length(coef)
    adjusted_exp = exp + digits - 1

    if digits <= context.precision and not above_emax?(adjusted_exp, context.emax) and
         not below_emin?(adjusted_exp, context.emin) do
      case signals do
        [] -> num
        _ -> error(signals, nil, num, context)
      end
    else
      round_to_context(num, signals, false, context, digits)
    end
  end

  defp context(num, signals, false, %Context{} = context, digits) do
    round_to_context(num, signals, false, context, digits)
  end

  @compile {:inline, round_to_context: 5}

  defp round_to_context(num, signals, sticky?, context, digits) do
    {result, prec_signals, digits} =
      precision(num, digits, context.precision, context.rounding, sticky?)

    {result, exp_signals} = exponent_limits(result, digits, context, num, sticky?)
    error(merge_signals(signals, prec_signals, exp_signals), nil, result, context)
  end

  # Flags are recorded in the order the signals are merged, so the order is
  # kept exactly. The first clauses only skip the membership scanning for the
  # two shapes that cover virtually every operation: the caller's signals
  # already cover the rounding ones, as in an inexact division, and rounding
  # being the only thing that signalled, as in any rounded result.
  defp merge_signals(signals, [], []), do: signals
  defp merge_signals(signals, prec_signals, []) when prec_signals == signals, do: signals
  defp merge_signals([], prec_signals, []), do: :lists.reverse(prec_signals)

  defp merge_signals(signals, prec_signals, exp_signals) do
    signals |> put_uniq(prec_signals) |> put_uniq(exp_signals)
  end

  # The exponent of a quantize result must be one a result can have:
  # `emin - precision + 1` to `emax`.
  defp exponent_in_range?(exp, %Context{emin: emin, emax: emax} = context) do
    (emin == :infinity or exp >= etiny(context)) and (emax == :infinity or exp <= emax)
  end

  # Why a nonzero quantize result with adjusted exponent `adjusted_exp` and
  # exponent `target_exp` cannot be represented in the context, or `nil` if it
  # can. Checked before rounding, the digit count also bounds the zeros
  # `do_round/5` pads with by the precision.
  defp quantize_invalid(adjusted_exp, target_exp, %Context{} = context) do
    cond do
      above_emax?(adjusted_exp, context.emax) ->
        "result exponent above emax"

      adjusted_exp - target_exp + 1 > context.precision ->
        "result has more digits than the precision"

      true ->
        nil
    end
  end

  # `result` is the value already rounded to precision, with `digits` digits;
  # `unrounded` and `sticky?` are what it was rounded from, for a subnormal
  # result that must be rounded again from scratch to avoid double rounding.
  defp exponent_limits(%Decimal{coef: coef} = result, _digits, _context, _unrounded, _sticky?)
       when coef in [:NaN, :inf],
       do: {result, []}

  # A zero has no digits to lose, so the limits bound its exponent alone: an
  # exponent above emax is lowered to it and one below etiny is raised to it,
  # signalling Clamped, the range every nonzero result is held to.
  defp exponent_limits(
         %Decimal{coef: 0, exp: exp} = result,
         _digits,
         context,
         _unrounded,
         _sticky?
       ) do
    %Context{emax: emax, emin: emin} = context

    cond do
      emax != :infinity and exp > emax ->
        {%{result | exp: emax}, [:clamped]}

      emin != :infinity and exp < etiny(context) ->
        {%{result | exp: etiny(context)}, [:clamped]}

      true ->
        {result, []}
    end
  end

  defp exponent_limits(
         %Decimal{exp: exp} = result,
         digits,
         %Context{} = context,
         unrounded,
         sticky?
       ) do
    adjusted_exp = exp + digits - 1

    cond do
      above_emax?(adjusted_exp, context.emax) ->
        {overflow_result(result, context), [:overflow, :inexact, :rounded]}

      below_emin?(adjusted_exp, context.emin) ->
        subnormal(unrounded, sticky?, context)

      # Tininess is judged before rounding, as in IEEE 754 decimal and the
      # General Decimal Arithmetic spec: a value just below emin that rounding
      # carried up to it still underflows.
      adjusted_exp == context.emin and adjust_exp(unrounded) < context.emin ->
        subnormal(unrounded, sticky?, context)

      true ->
        {result, []}
    end
  end

  # Gradual underflow: a nonzero value whose adjusted exponent is below emin
  # keeps the digits at or above etiny = emin - precision + 1 and is rounded
  # there, so it loses precision as it gets smaller instead of dropping to zero
  # at emin. Subnormal is signalled for every such value, Underflow only when
  # the rounding is inexact, and Clamped when it leaves zero. The result never
  # has more than `precision` digits: below emin there are fewer than
  # `precision` positions from etiny up, and a rounding carry adds one at most.
  #
  # Callers that pass a sticky bit always carry more than `precision` digits,
  # so a subnormal value with a sticky bit has its exponent below etiny.
  defp subnormal(%Decimal{sign: sign, coef: coef, exp: exp} = num, sticky?, context) do
    drop = Kernel.max(etiny(context) - exp, 0)

    if drop == 0 and not sticky? do
      {num, [:subnormal]}
    else
      {signif, guard, rest?} = drop_digits(coef, drop, sticky?)

      signif =
        if increment?(context.rounding, sign, signif, guard, rest?),
          do: signif + 1,
          else: signif

      signals =
        cond do
          signif == 0 -> [:underflow, :subnormal, :inexact, :rounded, :clamped]
          guard != 0 or rest? -> [:underflow, :subnormal, :inexact, :rounded]
          drop > 0 -> [:subnormal, :rounded]
          true -> [:subnormal]
        end

      {%Decimal{sign: sign, coef: signif, exp: exp + drop}, signals}
    end
  end

  # `split_digits/3` for a nonzero `coef` and a `drop` that can be far larger
  # than its digit count, from an exponent built through `new/3` or a large
  # negative `places` in `round/3`. When every digit is dropped, the guard digit
  # is a leading zero and the coefficient is all rest, without computing the
  # power of ten.
  defp drop_digits(coef, drop, sticky?) do
    if drop > coef_length(coef) do
      {0, 0, true}
    else
      split_digits(coef, drop, sticky?)
    end
  end

  defp above_emax?(_adjusted_exp, :infinity), do: false
  defp above_emax?(adjusted_exp, emax), do: adjusted_exp > emax

  defp below_emin?(_adjusted_exp, :infinity), do: false
  defp below_emin?(adjusted_exp, emin), do: adjusted_exp < emin

  defp etiny(%Context{emin: emin, precision: precision}), do: emin - precision + 1

  defp overflow_result(%Decimal{sign: sign}, %Context{rounding: rounding} = context) do
    if overflow_to_infinity?(rounding, sign) do
      %Decimal{sign: sign, coef: :inf}
    else
      %Decimal{
        sign: sign,
        coef: pow10(context.precision) - 1,
        exp: context.emax - context.precision + 1
      }
    end
  end

  defp overflow_to_infinity?(:down, _sign), do: false
  defp overflow_to_infinity?(:floor, sign), do: sign == -1
  defp overflow_to_infinity?(:ceiling, sign), do: sign == 1
  defp overflow_to_infinity?(_rounding, _sign), do: true

  defp put_uniq(list, []), do: list

  defp put_uniq(list, [elem | elems]) do
    list |> put_uniq(elem) |> put_uniq(elems)
  end

  defp put_uniq(list, elem) do
    if :lists.member(elem, list), do: list, else: [elem | list]
  end

  ## PARSING ##

  defp parse_limits!([]), do: @default_parse_limits

  defp parse_limits!(opts) do
    Enum.reduce(opts, @default_parse_limits, fn
      {:max_digits, value}, acc ->
        %{acc | max_digits: limit!(:max_digits, value)}

      {:max_exponent, value}, acc ->
        %{acc | max_exponent: limit!(:max_exponent, value)}

      {key, _value}, _acc ->
        raise ArgumentError, "unknown option #{inspect(key)}"
    end)
  end

  defp limit!(_key, :infinity), do: :infinity

  defp limit!(_key, value) when is_integer(value) and value >= 0, do: value

  defp limit!(key, value) do
    raise ArgumentError,
          "#{inspect(key)} must be a non-negative integer or :infinity, got: #{inspect(value)}"
  end

  # One pass counts the digits, which is what the limits are checked against,
  # and accumulates their value. Leading zeros carry no value, so only the
  # significant digits count against the accumulator: up to `@accum_digits` of
  # them the accumulator stays inside a machine word and the scan yields the
  # coefficient itself, with no intermediate list or binary. Beyond that it
  # would become a bignum and grow quadratically, so longer runs are counted
  # only and converted in one step - after the limit check, so that an
  # over-long input is still rejected without its coefficient ever being
  # materialized.
  @accum_digits 17

  defp parse_digits_count(<<?0, rest::binary>>, count, leading_zeros, acc)
       when count == leading_zeros do
    parse_digits_count(rest, count + 1, leading_zeros + 1, acc)
  end

  defp parse_digits_count(<<digit, rest::binary>>, count, leading_zeros, acc)
       when digit in ?0..?9 and count - leading_zeros < @accum_digits do
    parse_digits_count(rest, count + 1, leading_zeros, acc * 10 + (digit - ?0))
  end

  defp parse_digits_count(<<digit, rest::binary>>, count, leading_zeros, acc)
       when digit in ?0..?9 do
    parse_digits_count(rest, count + 1, leading_zeros, acc)
  end

  defp parse_digits_count(rest, count, leading_zeros, acc) do
    {count, leading_zeros, acc, rest}
  end

  defp parse_unsign(<<first, remainder::size(7)-binary, rest::binary>> = bin, _limits)
       when first in [?i, ?I] do
    case String.downcase(remainder, :ascii) do
      "nfinity" -> {%Decimal{coef: :inf}, rest}
      "nf" <> _ -> {%Decimal{coef: :inf}, binary_part(bin, 3, byte_size(bin) - 3)}
      _ -> :error
    end
  end

  defp parse_unsign(<<first, remainder::size(2)-binary, rest::binary>>, _limits)
       when first in [?i, ?I] do
    if String.downcase(remainder, :ascii) == "nf" do
      {%Decimal{coef: :inf}, rest}
    else
      :error
    end
  end

  defp parse_unsign(<<first, remainder::size(2)-binary, rest::binary>>, _limits)
       when first in [?n, ?N] do
    if String.downcase(remainder, :ascii) == "an" do
      {%Decimal{coef: :NaN}, rest}
    else
      :error
    end
  end

  defp parse_unsign(bin, limits) do
    {int_size, leading_zeros, acc, after_int} = parse_digits_count(bin, 0, 0, 0)

    {total_size, leading_zeros, acc, after_float} =
      case after_int do
        <<?., after_dot::binary>> -> parse_digits_count(after_dot, int_size, leading_zeros, acc)
        _ -> {int_size, leading_zeros, acc, after_int}
      end

    cond do
      total_size == 0 ->
        :error

      exceeds_limit?(total_size - leading_zeros, limits.max_digits) ->
        parse_integer_trailing_zeros(
          bin,
          int_size,
          total_size,
          leading_zeros,
          after_float,
          limits
        )

      true ->
        float_size = total_size - int_size

        case parse_exp(after_float, float_size, limits.max_exponent) do
          {:ok, exp, rest} ->
            coef = parse_coef(bin, int_size, float_size, total_size - leading_zeros, acc)
            {%Decimal{coef: coef, exp: exp}, rest}

          :error ->
            :error
        end
    end
  end

  # `to_string(d, :normal)` writes a positive exponent as trailing zeros, so an
  # integer over the digit limit is checked again with them counted as exponent.
  # A negative written exponent can offset the zeros moved, so it is read
  # first: moving `fold` zeros gives a final exponent of
  # `explicit_exp + fold`, which has to stay within the exponent limit, and
  # no more zeros are moved than the exponent limit plus that offset allows.
  # The written exponent is bounded by the exponent limit plus the
  # significant digit count, since moving every significant digit could not
  # bring a larger magnitude back within the limit, so a long run of exponent
  # digits is still rejected without being converted.
  defp parse_integer_trailing_zeros(bin, size, size, leading_zeros, after_int, limits) do
    significant = size - leading_zeros
    digits = binary_part(bin, 0, size)

    with {:ok, explicit_exp, rest} <-
           parse_exp(after_int, 0, exponent_peek_limit(limits.max_exponent, significant)),
         fold_limit = fold_limit(limits.max_exponent, explicit_exp),
         true <- fold_limit >= significant - limits.max_digits,
         trailing_zeros = count_trailing_zeros(digits, 0, fold_limit),
         false <- exceeds_limit?(significant - trailing_zeros, limits.max_digits),
         exp = explicit_exp + trailing_zeros,
         true <- within_exponent_limit?(exp, limits.max_exponent) do
      coef = :erlang.binary_to_integer(binary_part(digits, 0, size - trailing_zeros))
      {%Decimal{coef: coef, exp: exp}, rest}
    else
      _ -> :error
    end
  end

  defp parse_integer_trailing_zeros(_bin, _int_size, _total_size, _leading, _rest, _limits),
    do: :error

  defp exponent_peek_limit(:infinity, _significant), do: :infinity
  defp exponent_peek_limit(max_exponent, significant), do: max_exponent + significant

  defp fold_limit(:infinity, _explicit_exp), do: :infinity

  defp fold_limit(max_exponent, explicit_exp),
    do: max_exponent - Kernel.min(explicit_exp, 0)

  defp count_trailing_zeros(digits, count, max)
       when count < byte_size(digits) and count != max do
    if :binary.at(digits, byte_size(digits) - count - 1) == ?0 do
      count_trailing_zeros(digits, count + 1, max)
    else
      count
    end
  end

  defp count_trailing_zeros(_digits, count, _max), do: count

  # Short coefficients came out of the scan already. Longer ones convert each
  # digit run separately and shift the integer part up, rather than copying the
  # two runs into one binary to convert together. A fraction can only exist
  # when a dot was consumed, so its digits sit at `int_size + 1` in the input.
  # A fraction holding every significant digit is converted from its first
  # significant digit, so the work depends on the digit count and not on how
  # many zeros come before it. Otherwise the integer part is nonzero and the
  # fraction is shorter than the significant digits, which bounds the shift.
  defp parse_coef(_bin, _int_size, _float_size, significant, acc)
       when significant <= @accum_digits,
       do: acc

  defp parse_coef(bin, int_size, 0, _significant, _acc) do
    :erlang.binary_to_integer(binary_part(bin, 0, int_size))
  end

  defp parse_coef(bin, int_size, float_size, significant, _acc)
       when significant <= float_size do
    :erlang.binary_to_integer(
      binary_part(bin, int_size + 1 + float_size - significant, significant)
    )
  end

  defp parse_coef(bin, int_size, float_size, _significant, _acc) do
    int = :erlang.binary_to_integer(binary_part(bin, 0, int_size))
    frac = :erlang.binary_to_integer(binary_part(bin, int_size + 1, float_size))
    int * pow10(float_size) + frac
  end

  # `e` notation. The digits are checked against the limit before being turned
  # into an integer, so `1e<a million digits>` is rejected without ever being
  # materialized. With no exponent, or no digits after the marker - in which
  # case the marker is not part of the number - only the fraction digits count.
  defp parse_exp(<<e, rest::binary>> = bin, float_size, max_exponent) when e in [?e, ?E] do
    {negative?, digits} =
      case rest do
        <<?-, tail::binary>> -> {true, tail}
        <<?+, tail::binary>> -> {false, tail}
        _ -> {false, rest}
      end

    case parse_digits_count(digits, 0, 0, 0) do
      {0, _leading_zeros, _acc, _rest} ->
        no_exp(bin, float_size, max_exponent)

      {size, leading_zeros, acc, rest} ->
        exp_value(digits, size, leading_zeros, acc, negative?, rest, float_size, max_exponent)
    end
  end

  defp parse_exp(bin, float_size, max_exponent), do: no_exp(bin, float_size, max_exponent)

  defp no_exp(rest, float_size, max_exponent) do
    exp = -float_size
    if within_exponent_limit?(exp, max_exponent), do: {:ok, exp, rest}, else: :error
  end

  defp exp_value(digits, size, leading_zeros, acc, negative?, rest, float_size, :infinity) do
    value = exp_digits_value(digits, size, leading_zeros, acc)
    {:ok, exponent(value, negative?, float_size), rest}
  end

  defp exp_value(digits, size, leading_zeros, acc, negative?, rest, float_size, max_exponent) do
    # More digits than the largest allowed exponent has cannot be within the
    # limit, and rejecting on the count alone keeps a hostile exponent from
    # being turned into an integer at all. What survives is at most one digit
    # longer than the limit, so the limit check below settles it.
    if size - leading_zeros > coef_length(max_exponent + Kernel.abs(float_size)) do
      :error
    else
      value = exp_digits_value(digits, size, leading_zeros, acc)
      exp = exponent(value, negative?, float_size)

      if within_exponent_limit?(exp, max_exponent), do: {:ok, exp, rest}, else: :error
    end
  end

  defp exponent(value, true, float_size), do: -value - float_size
  defp exponent(value, false, float_size), do: value - float_size

  defp exp_digits_value(_digits, size, leading_zeros, acc)
       when size - leading_zeros <= @accum_digits,
       do: acc

  defp exp_digits_value(digits, size, leading_zeros, _acc) do
    :erlang.binary_to_integer(binary_part(digits, leading_zeros, size - leading_zeros))
  end

  defp decimal_within_limits?(%Decimal{coef: coef, exp: exp}, limits) do
    not exceeds_limit?(decimal_digit_count(coef), limits.max_digits) and
      within_exponent_limit?(exp, limits.max_exponent)
  end

  defp decimal_digit_count(coef) when coef in [:NaN, :inf], do: 0
  defp decimal_digit_count(coef), do: coef_length(coef)

  defp exceeds_limit?(_value, :infinity), do: false
  defp exceeds_limit?(value, limit), do: value > limit

  defp within_exponent_limit?(_exp, :infinity), do: true
  defp within_exponent_limit?(exp, max_exponent), do: Kernel.abs(exp) <= max_exponent

  # Util

  defp decimal(%Decimal{} = num), do: num
  defp decimal(num) when is_integer(num), do: new(num)
  defp decimal(num) when is_binary(num), do: new(num)

  defp decimal(other) when is_float(other) do
    raise ArgumentError,
          "implicit conversion of #{inspect(other)} to Decimal is not allowed. Use Decimal.from_float/1"
  end

  # Most operations signal nothing, and with no signals there are no flags to
  # add and no trap to fire: the context is unchanged, so the copy and the
  # process dictionary write are skipped entirely.
  defp handle_error([], _reason, result, _context), do: {:ok, result}

  defp handle_error(signals, reason, result, context) when is_list(signals) do
    do_handle_error(signals, reason, result, context)
  end

  defp handle_error(signal, reason, result, context) do
    do_handle_error([signal], reason, result, context)
  end

  defp do_handle_error(signals, reason, result, context) do
    %Context{flags: old_flags, traps: traps} = context = context || Context.get()
    {flags, trap} = record_signals(signals, old_flags, traps, nil)

    # Flags are sticky, so an already recorded signal leaves the context
    # untouched: in a loop that keeps signalling the same thing, only the first
    # operation writes.
    if flags !== old_flags do
      Context.set(%{context | flags: flags})
    end

    case trap do
      nil -> {:ok, result}
      error_signal -> {:error, [signal: error_signal, reason: reason]}
    end
  end

  # Adds each signal to the flags unless already there, and finds the first
  # signal that is trapped, in one pass over the signals.
  defp record_signals([], flags, _traps, trap), do: {flags, trap}

  defp record_signals([signal | signals], flags, traps, trap) do
    flags = if :lists.member(signal, flags), do: flags, else: [signal | flags]
    trap = if trap == nil and :lists.member(signal, traps), do: signal, else: trap
    record_signals(signals, flags, traps, trap)
  end

  # The `:short` option, added in OTP 25, renders the same digits as
  # `:io_lib_format.fwrite_g/1` straight into a binary.
  if String.to_integer(System.otp_release()) >= 25 do
    defp float_to_shortest(float), do: :erlang.float_to_binary(float, [:short])
  else
    defp float_to_shortest(float), do: IO.iodata_to_binary(:io_lib_format.fwrite_g(float))
  end

  # The shortest representation is always `-?D+.D+` with an optional `e-?D+`,
  # and at most 17 significant digits with an exponent within ±324, inside the
  # default parse limits, so it is read in one pass instead of going through
  # `parse/1`. Exponent notation has one digit before the point and a
  # redundant fraction when that digit is all there is: `1.0e5` is read as a
  # coefficient of 1, not 10 with the exponent one lower.
  defp shortest_to_decimal(<<?-, rest::binary>>), do: %{shortest_to_decimal(rest) | sign: -1}
  defp shortest_to_decimal(binary), do: shortest_integer_part(binary, 0)

  defp shortest_integer_part(<<?., rest::binary>>, coef), do: shortest_fraction(rest, coef, 0)

  defp shortest_integer_part(<<digit, rest::binary>>, coef),
    do: shortest_integer_part(rest, coef * 10 + digit - ?0)

  defp shortest_fraction(<<"0e", exp::binary>>, coef, 0),
    do: %Decimal{coef: coef, exp: :erlang.binary_to_integer(exp)}

  defp shortest_fraction(<<?e, exp::binary>>, coef, digits),
    do: %Decimal{coef: coef, exp: :erlang.binary_to_integer(exp) - digits}

  defp shortest_fraction(<<digit, rest::binary>>, coef, digits),
    do: shortest_fraction(rest, coef * 10 + digit - ?0, digits + 1)

  defp shortest_fraction(<<>>, coef, digits), do: %Decimal{coef: coef, exp: -digits}

  # An adjusted exponent strictly inside ±308 puts the value between
  # 10^adjusted and 10^(adjusted+1), clear of both DBL_MAX and DBL_MIN. Only
  # the extremes need the exact comparisons below.
  defp check_dbl_min_max(%Decimal{coef: 0} = num), do: num

  defp check_dbl_min_max(%Decimal{} = num) do
    if Kernel.abs(adjust_exp(num)) < 308 do
      num
    else
      check_dbl_range(num)
    end
  end

  defp check_dbl_range(%Decimal{sign: 1} = num) do
    cond do
      Decimal.gt?(num, dbl_max(1)) ->
        raise Error, reason: "number bigger than DBL_MAX: #{inspect(num)}"

      Decimal.gt?(num, zero(1)) and Decimal.lt?(num, dbl_min(1)) ->
        raise Error, reason: "number smaller than DBL_MIN: #{inspect(num)}"

      true ->
        num
    end
  end

  defp check_dbl_range(num) do
    cond do
      Decimal.lt?(num, dbl_max(-1)) ->
        raise Error, reason: "negative number smaller than DBL_MAX: #{inspect(num)}"

      Decimal.lt?(num, zero(-1)) and Decimal.gt?(num, dbl_min(-1)) ->
        raise Error, reason: "negative number bigger than DBL_MIN: #{inspect(num)}"

      true ->
        num
    end
  end

  defp dbl_min(sign), do: %Decimal{sign: sign, coef: 22_250_738_585_072_014, exp: -324}
  defp zero(sign), do: %Decimal{sign: sign, coef: 0, exp: 0}
  defp dbl_max(sign), do: %Decimal{sign: sign, coef: 17_976_931_348_623_158, exp: 292}
end

defimpl Inspect, for: Decimal do
  def inspect(dec, _opts) do
    "Decimal.new(\"" <> Decimal.to_string(dec, :scientific, max_digits: :infinity) <> "\")"
  end
end

defimpl String.Chars, for: Decimal do
  def to_string(dec) do
    Decimal.to_string(dec, :scientific, max_digits: :infinity)
  end
end

# TODO: remove when we require Elixir 1.18
if Code.ensure_loaded?(JSON.Encoder) and function_exported?(JSON.Encoder, :encode, 2) do
  defimpl JSON.Encoder, for: Decimal do
    def encode(decimal, _encoder) do
      [?", Decimal.to_string(decimal, :scientific, max_digits: :infinity), ?"]
    end
  end
end
