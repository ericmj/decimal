defmodule Decimal.LibmpdecTest do
  # Differential tests against CPython's decimal module, which implements the
  # General Decimal Arithmetic specification with libmpdec. Each property runs
  # the same operation with the same context through decimal and through
  # libmpdec_server.py, and compares the sign, coefficient and exponent of the
  # results and the flags the operation set, or the signal it trapped.
  #
  # test_helper.exs excludes the :libmpdec tag when python3 with the C decimal
  # module isn't on the path.
  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Decimal.Context

  @moduletag :libmpdec

  @runs 1_000

  @roundings [:down, :half_up, :half_even, :ceiling, :floor, :half_down, :up]

  @signals [
    :invalid_operation,
    :division_by_zero,
    :overflow,
    :underflow,
    :subnormal,
    :inexact,
    :rounded,
    :clamped
  ]

  defmodule Server do
    use GenServer

    @script Path.expand("libmpdec_server.py", __DIR__)

    def start_link(_opts), do: GenServer.start_link(__MODULE__, nil)

    def call(server, line), do: GenServer.call(server, {:call, line}, :infinity)

    @impl true
    def init(nil) do
      python = System.find_executable("python3")
      args = ["-I", @script]
      opts = [:binary, :exit_status, {:line, 1_000_000}, args: args]
      {:ok, Port.open({:spawn_executable, python}, opts)}
    end

    @impl true
    def handle_call({:call, line}, _from, port) do
      Port.command(port, [line, ?\n])

      receive do
        {^port, {:data, {:eol, response}}} -> {:reply, response, port}
        {^port, {:exit_status, status}} -> {:stop, {:python_exit, status}, port}
      end
    end
  end

  setup_all do
    {:ok, server} = start_supervised(Server)
    %{server: server}
  end

  describe "arithmetic" do
    property "add/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :add, [a, b], fn -> Decimal.add(a, b) end)
      end
    end

    property "sub/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :sub, [a, b], fn -> Decimal.sub(a, b) end)
      end
    end

    property "mult/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :mult, [a, b], fn -> Decimal.mult(a, b) end)
      end
    end

    property "div/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :div, [a, b], fn -> Decimal.div(a, b) end)
      end
    end

    property "div_int/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :div_int, [a, b], fn -> Decimal.div_int(a, b) end)
      end
    end

    property "rem/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :rem, [a, b], fn -> Decimal.rem(a, b) end)
      end
    end

    property "div_rem/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :div_rem, [a, b], fn ->
          Tuple.to_list(Decimal.div_rem(a, b))
        end)
      end
    end

    property "sqrt/1", %{server: server} do
      check all(ctx <- context(), a <- operand(ctx, [1, 1, 1, -1]), max_runs: @runs) do
        assert_same(server, ctx, :sqrt, [a], fn -> Decimal.sqrt(a) end)
      end
    end
  end

  describe "rounding" do
    property "normalize/1", %{server: server} do
      check all(ctx <- context(), a <- operand(ctx), max_runs: @runs) do
        assert_same(server, ctx, :normalize, [a], fn -> Decimal.normalize(a) end)
      end
    end

    property "round/3", %{server: server} do
      check all(
              ctx <- context(),
              a <- operand(ctx),
              places <- places(ctx, a),
              mode <- StreamData.member_of(@roundings),
              max_runs: @runs
            ) do
        assert_same(server, ctx, :round, [a, places, mode], fn ->
          Decimal.round(a, places, mode)
        end)
      end
    end

    property "apply_context/1", %{server: server} do
      check all(ctx <- context(), a <- operand(ctx), max_runs: @runs) do
        assert_same(server, ctx, :apply_context, [a], fn -> Decimal.apply_context(a) end)
      end
    end
  end

  describe "sign" do
    property "abs/1", %{server: server} do
      check all(ctx <- context(), a <- operand(ctx), max_runs: @runs) do
        assert_same(server, ctx, :abs, [a], fn -> Decimal.abs(a) end)
      end
    end

    property "negate/1", %{server: server} do
      check all(ctx <- context(), a <- operand(ctx), max_runs: @runs) do
        assert_same(server, ctx, :negate, [a], fn -> Decimal.negate(a) end)
      end
    end
  end

  describe "comparison" do
    property "compare/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :compare, [a, b], fn -> compare_result(Decimal.compare(a, b)) end)
      end
    end

    property "max/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :max, [a, b], fn -> Decimal.max(a, b) end)
      end
    end

    property "min/2", %{server: server} do
      check all(ctx <- context(), {a, b} <- operands(ctx), max_runs: @runs) do
        assert_same(server, ctx, :min, [a, b], fn -> Decimal.min(a, b) end)
      end
    end
  end

  describe "integers" do
    property "to_integer/1", %{server: server} do
      check all(ctx <- context(), a <- integral_operand(ctx), max_runs: @runs) do
        assert_same(server, ctx, :to_integer, [a], fn ->
          try do
            Decimal.to_integer(a)
          rescue
            ArgumentError -> :error
          end
        end)
      end
    end

    property "new/1 with an integer", %{server: server} do
      check all(int <- integer_operand(), max_runs: @runs) do
        assert_same(server, %Context{}, :from_integer, [int], fn -> Decimal.new(int) end)
      end
    end
  end

  ## Comparison

  defp assert_same(server, ctx, op, args, fun) do
    unless known_difference?(op, args, ctx) do
      assert_same!(server, ctx, op, args, fun)
    end
  end

  defp assert_same!(server, ctx, op, args, fun) do
    expected = libmpdec(server, ctx, op, args)
    actual = decimal(ctx, fun)

    unless same?(actual, expected) do
      flunk("""
      decimal and libmpdec disagree on #{op}

      operands: #{Enum.map_join(args, " ", &inspect/1)}
      context:  #{inspect(%{ctx | flags: []})}
      decimal:  #{inspect(actual)}
      libmpdec: #{inspect(expected)}
      """)
    end
  end

  defp same?({:ok, flags, results}, {:ok, expected_flags, expected_results}) do
    Enum.sort(flags) == expected_flags and
      Enum.map(List.wrap(results), &value/1) == expected_results
  end

  # Both raise once the flags are recorded. When more than one trapped signal
  # is raised, decimal reports the first in its signal list and libmpdec
  # reports them all.
  defp same?({:trap, flags, signal}, {:trap, expected_flags, trapped}) do
    Enum.sort(flags) == expected_flags and signal in trapped
  end

  defp same?(_actual, _expected), do: false

  defp decimal(ctx, fun) do
    Context.with(ctx, fn ->
      try do
        fun.()
      rescue
        error in Decimal.Error -> {:trap, Context.get().flags, error.signal}
      else
        result -> {:ok, Context.get().flags, result}
      end
    end)
  end

  defp value(%Decimal{sign: sign, coef: :NaN}), do: {sign, :NaN}
  defp value(%Decimal{sign: sign, coef: :inf}), do: {sign, :inf}
  defp value(%Decimal{sign: sign, coef: coef, exp: exp}), do: {sign, coef, exp}
  defp value(other), do: other

  defp compare_result(:lt), do: %Decimal{sign: -1, coef: 1, exp: 0}
  defp compare_result(:eq), do: %Decimal{sign: 1, coef: 0, exp: 0}
  defp compare_result(:gt), do: %Decimal{sign: 1, coef: 1, exp: 0}

  ## Known differences

  # Cases where decimal gives a different result or different flags than the
  # specification by design are skipped.
  defp known_difference?(op, args, ctx) do
    rem_by_zero?(op, args, ctx) or compare_nan?(op, args, ctx) or
      div_by_infinity_unbounded?(op, args, ctx)
  end

  # rem/2 and div_rem/2 return a zero remainder and signal :division_by_zero
  # for a zero divisor. The spec's remainder is NaN with :invalid_operation.
  defp rem_by_zero?(op, [a, b], _ctx) when op in [:rem, :div_rem],
    do: is_integer(a.coef) and a.coef != 0 and b.coef == 0

  defp rem_by_zero?(_op, _args, _ctx), do: false

  # compare/2 signals :invalid_operation and raises for a NaN operand even
  # when the signal isn't trapped. The spec's compare returns NaN quietly.
  defp compare_nan?(:compare, [a, b], _ctx), do: :NaN in [a.coef, b.coef]
  defp compare_nan?(_op, _args, _ctx), do: false

  # div/2 of a finite number by ±Infinity returns zero at etiny, and an
  # unbounded emin has no etiny. The test runs emin :infinity as libmpdec's
  # smallest emin, where the zero gets that context's etiny.
  defp div_by_infinity_unbounded?(:div, [a, b], ctx),
    do: ctx.emin == :infinity and is_integer(a.coef) and b.coef == :inf

  defp div_by_infinity_unbounded?(_op, _args, _ctx), do: false

  ## Protocol, see libmpdec_server.py

  defp libmpdec(server, ctx, op, args) do
    request =
      Enum.join(
        [
          op,
          ctx.precision,
          ctx.rounding,
          limit(ctx.emax),
          limit(ctx.emin),
          signal_list(ctx.traps)
          | Enum.map(args, &encode/1)
        ],
        " "
      )

    case String.split(Server.call(server, request), " ") do
      ["ok", flags | results] -> {:ok, parse_signals(flags), Enum.map(results, &decode/1)}
      ["trap", flags, trapped] -> {:trap, parse_signals(flags), parse_signals(trapped)}
    end
  end

  defp limit(:infinity), do: "inf"
  defp limit(limit), do: Integer.to_string(limit)

  defp signal_list([]), do: "-"
  defp signal_list(signals), do: Enum.join(signals, ",")

  defp parse_signals("-"), do: []

  defp parse_signals(signals) do
    signals |> String.split(",") |> Enum.map(&String.to_existing_atom/1) |> Enum.sort()
  end

  defp encode(%Decimal{sign: sign, coef: :NaN}), do: sign(sign) <> "NaN"
  defp encode(%Decimal{sign: sign, coef: :inf}), do: sign(sign) <> "Inf"

  defp encode(%Decimal{sign: sign, coef: coef, exp: exp}),
    do: sign(sign) <> Integer.to_string(coef) <> "E" <> Integer.to_string(exp)

  defp encode(other), do: to_string(other)

  defp sign(1), do: "+"
  defp sign(-1), do: "-"

  defp decode("+" <> number), do: decode(1, number)
  defp decode("-" <> number), do: decode(-1, number)
  defp decode("#" <> integer), do: String.to_integer(integer)
  defp decode("error"), do: :error

  defp decode(sign, "NaN"), do: {sign, :NaN}
  defp decode(sign, "Inf"), do: {sign, :inf}

  defp decode(sign, number) do
    [coef, exp] = String.split(number, "E")
    {sign, String.to_integer(coef), String.to_integer(exp)}
  end

  ## Generators

  # Small precisions and exponent limits put rounding, overflow, underflow
  # and subnormal results within reach of operands with few digits.
  defp context do
    gen all(
          precision <-
            StreamData.frequency([
              {6, StreamData.integer(1..9)},
              {2, StreamData.integer(10..40)},
              {1, StreamData.constant(34)}
            ]),
          rounding <- StreamData.member_of(@roundings),
          {emin, emax} <-
            StreamData.frequency([
              {5, StreamData.tuple({StreamData.integer(-30..0), StreamData.integer(0..30)})},
              {2, StreamData.constant({-6143, 6144})},
              {1, StreamData.constant({:infinity, :infinity})},
              {1, StreamData.tuple({StreamData.integer(-30..0), StreamData.constant(:infinity)})},
              {1, StreamData.tuple({StreamData.constant(:infinity), StreamData.integer(0..30)})}
            ]),
          traps <-
            StreamData.frequency([
              {3, StreamData.constant([])},
              {3, StreamData.constant([:invalid_operation, :division_by_zero])},
              {2, StreamData.uniq_list_of(StreamData.member_of(@signals), max_length: 3)}
            ])
        ) do
      %Context{precision: precision, rounding: rounding, emin: emin, emax: emax, traps: traps}
    end
  end

  defp operands(ctx) do
    StreamData.frequency([
      {3, StreamData.tuple({operand(ctx), operand(ctx)})},
      # Exponents close to each other keep integer division quotients within
      # the precision.
      {2,
       gen all(
             a <- operand(ctx),
             b <- operand(ctx),
             shift <- StreamData.integer(-3..3)
           ) do
         {a, close_exponent(b, a, shift)}
       end}
    ])
  end

  defp close_exponent(%Decimal{coef: coef} = b, %Decimal{exp: exp}, shift) when is_integer(coef),
    do: %{b | exp: exp + shift}

  defp close_exponent(b, _a, _shift), do: b

  defp operand(ctx, signs \\ [1, -1]) do
    StreamData.frequency([
      {1, StreamData.map(StreamData.member_of(signs), &%Decimal{sign: &1, coef: :NaN, exp: 0})},
      {1, StreamData.map(StreamData.member_of(signs), &%Decimal{sign: &1, coef: :inf, exp: 0})},
      {2, finite(ctx, signs, StreamData.constant(0))},
      {14, finite(ctx, signs, coefficient(ctx.precision))}
    ])
  end

  defp integral_operand(ctx) do
    StreamData.frequency([
      {1, operand(ctx)},
      {1,
       gen all(
             a <- finite(ctx, [1, -1], coefficient(ctx.precision)),
             zeros <- StreamData.integer(0..5)
           ) do
         %{a | coef: a.coef * Integer.pow(10, zeros), exp: -zeros}
       end}
    ])
  end

  defp integer_operand() do
    StreamData.one_of([
      StreamData.integer(),
      StreamData.map(coefficient(40), &(-&1)),
      coefficient(40)
    ])
  end

  defp finite(ctx, signs, coefficients) do
    gen all(
          sign <- StreamData.member_of(signs),
          coef <- coefficients,
          exp <- exponent(ctx)
        ) do
      %Decimal{sign: sign, coef: coef, exp: exp}
    end
  end

  # Up to twice the precision in digits, with zeros, fives and nines more
  # likely than other digits so that ties, carries and trailing zeros come up.
  defp coefficient(precision) do
    digit =
      StreamData.frequency([
        {4, StreamData.integer(0..9)},
        {1, StreamData.member_of([0, 5, 9])}
      ])

    max_length = Kernel.min(2 * precision + 2, 80)

    gen all(digits <- StreamData.list_of(digit, min_length: 1, max_length: max_length)) do
      Enum.reduce(digits, 0, &(&2 * 10 + &1))
    end
  end

  defp exponent(%Context{precision: precision, emin: emin, emax: emax}) do
    near_zero = StreamData.integer((-precision - 5)..(precision + 5))

    low = if emin == :infinity, do: -60, else: emin - 2 * precision - 2
    high = if emax == :infinity, do: 60, else: emax + 2

    StreamData.frequency([
      {2, near_zero},
      {1, StreamData.integer(low..high)},
      {1, StreamData.member_of([low, high, low + precision, high - precision])}
    ])
  end

  defp places(ctx, %Decimal{coef: coef, exp: exp}) when is_integer(coef) do
    StreamData.frequency([
      {3, StreamData.integer((-exp - ctx.precision - 2)..(-exp + 3))},
      {1, StreamData.map(exponent(ctx), &(-&1))}
    ])
  end

  defp places(ctx, _special), do: StreamData.map(exponent(ctx), &(-&1))
end
