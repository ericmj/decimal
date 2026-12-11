defmodule Decimal.DecTestTest do
  # Runs the General Decimal Arithmetic testcases, version 2.62, from
  # https://speleotrove.com/decimal/dectest.html. test/dectest.sh downloads
  # them into test/dectest, and the tests are skipped until it has. Each file
  # is one test. A testcase line is
  #
  #     id operation operand... -> result condition...
  #
  # and directives such as `precision: 9` set the context for the cases after
  # them. Each case runs with that context and no traps, and its result's sign,
  # coefficient and exponent and the flags it set are compared with the
  # expected result and conditions.
  use ExUnit.Case, async: true

  alias Decimal.Context

  @dir Path.expand("../dectest", __DIR__)

  # The files with operations decimal implements.
  @files ~w(
    abs add base clamp compare divide divideint inexact max min minus multiply plus quantize
    randombound32 randoms reduce remainder rescale rounding squareroot subtract
    ddAbs ddAdd ddBase ddCompare ddDivide ddDivideInt ddMax ddMin ddMinus ddMultiply ddPlus
    ddQuantize ddReduce ddRemainder ddSubtract
    dqAbs dqAdd dqBase dqCompare dqDivide dqDivideInt dqMax dqMin dqMinus dqMultiply dqPlus
    dqQuantize dqReduce dqRemainder dqSubtract
    dsBase
  )

  unless Enum.all?(@files, &File.exists?(Path.join(@dir, &1 <> ".decTest"))) do
    @moduletag skip: "run test/dectest.sh to download the decTest files"
  end

  @default_context %{
    precision: 9,
    rounding: :half_up,
    emax: 999,
    emin: -999,
    clamp: 0,
    extended: 1
  }

  @roundings %{
    "ceiling" => :ceiling,
    "down" => :down,
    "floor" => :floor,
    "half_down" => :half_down,
    "half_even" => :half_even,
    "half_up" => :half_up,
    "up" => :up
  }

  # The spec's conditions as decimal's signals. Conditions that only refine
  # Invalid operation set its flag.
  @conditions %{
    "clamped" => :clamped,
    "conversion_syntax" => :invalid_operation,
    "division_by_zero" => :division_by_zero,
    "division_impossible" => :invalid_operation,
    "division_undefined" => :invalid_operation,
    "inexact" => :inexact,
    "insufficient_storage" => :invalid_operation,
    "invalid_context" => :invalid_operation,
    "invalid_operation" => :invalid_operation,
    "overflow" => :overflow,
    "rounded" => :rounded,
    "subnormal" => :subnormal,
    "underflow" => :underflow
  }

  @operations %{
    "abs" => {:abs, 1},
    "add" => {:add, 2},
    "subtract" => {:sub, 2},
    "multiply" => {:mult, 2},
    "divide" => {:div, 2},
    "divideint" => {:div_int, 2},
    "remainder" => {:rem, 2},
    "squareroot" => {:sqrt, 1},
    "reduce" => {:normalize, 1},
    "compare" => {:compare, 2},
    "max" => {:max, 2},
    "min" => {:min, 2},
    "minus" => {:negate, 1},
    "plus" => {:apply_context, 1},
    "quantize" => {:round, 2},
    "rescale" => {:rescale, 2},
    "tosci" => {:parse, 1},
    "apply" => {:parse, 1}
  }

  for file <- @files do
    @path Path.join(@dir, file <> ".decTest")

    test file do
      run_file(@path)
    end
  end

  defp run_file(path) do
    {_context, mismatches} =
      path
      |> File.stream!()
      |> Enum.reduce({@default_context, []}, fn line, {context, mismatches} ->
        case parse_line(line) do
          :blank ->
            {context, mismatches}

          {:directive, key, value} ->
            {directive(context, key, value), mismatches}

          {:case, testcase} ->
            case run_case(testcase, context) do
              {:mismatch, mismatch} ->
                {context, [mismatch | mismatches]}

              _ok_or_skip ->
                {context, mismatches}
            end
        end
      end)

    assert mismatches == [], Enum.join(Enum.reverse(mismatches), "\n")
  end

  ## Running a case

  defp run_case(%{id: id} = testcase, context) do
    with {:ok, {fun, operation}} <- operation(testcase),
         :ok <- supported_context(context),
         {:ok, operands} <- operands(testcase, operation),
         {:ok, expected} <- expected(testcase, operation),
         :ok <- clamp(context, testcase, expected),
         nil <- known_difference(id) do
      actual = run(fun, operands, context)

      if actual == expected do
        :ok
      else
        {:mismatch,
         "#{id}: #{testcase.line}\n    context:  #{inspect(context)}\n    expected: " <>
           "#{inspect(expected)}\n    actual:   #{inspect(actual)}"}
      end
    else
      skip -> skip
    end
  end

  defp run(fun, operands, context) do
    decimal_context = %Context{
      precision: context.precision,
      rounding: context.rounding,
      emax: context.emax,
      emin: context.emin,
      traps: []
    }

    Context.with(decimal_context, fn ->
      result =
        try do
          value(apply(fun, operands))
        rescue
          error -> {:raised, error}
        end

      {result, Enum.sort(Context.get().flags)}
    end)
  end

  defp operation(%{operation: name, operands: operands}) do
    case Map.fetch(@operations, name) do
      {:ok, {operation, arity}} when length(operands) == arity ->
        {:ok, {function(operation), operation}}

      _ ->
        {:skip, :operation}
    end
  end

  defp function(:compare), do: &Decimal.compare/2

  defp function(:round) do
    fn num, %Decimal{exp: exp} -> Decimal.round(num, -exp, Context.get().rounding) end
  end

  defp function(:rescale) do
    fn num, exp -> Decimal.round(num, -Decimal.to_integer(exp), Context.get().rounding) end
  end

  # to-number: a string that isn't a number is NaN with Conversion syntax,
  # which decimal reports by returning :error. Parsed numbers are rounded to
  # the context.
  defp function(:parse) do
    fn string ->
      case Decimal.parse(string, max_digits: :infinity, max_exponent: :infinity) do
        {num, ""} -> Decimal.apply_context(num)
        _error -> :conversion_syntax
      end
    end
  end

  defp function(operation), do: Function.capture(Decimal, operation, arity(operation))

  defp arity(operation) when operation in [:abs, :sqrt, :normalize, :negate, :apply_context],
    do: 1

  defp arity(_operation), do: 2

  # decimal only implements the extended arithmetic, without 05up rounding.
  defp supported_context(context) do
    cond do
      context.extended != 1 -> {:skip, :subset_arithmetic}
      context.rounding == :round_05up -> {:skip, :rounding}
      true -> :ok
    end
  end

  # decimal has no clamp. Clamp 1 lowers a result's exponent to at most
  # emax - precision + 1, padding the coefficient with zeros, so the cases
  # whose result has that exponent or signals Clamped are skipped and the
  # others run.
  defp clamp(%{clamp: 1} = context, testcase, {result, _flags}) do
    clamped? =
      "clamped" in testcase.conditions or
        match?({_sign, _coef, exp} when exp == context.emax - context.precision + 1, result)

    if clamped?, do: {:skip, :clamp}, else: :ok
  end

  defp clamp(_context, _testcase, _expected), do: :ok

  defp operands(%{operands: operands}, :parse), do: {:ok, operands}

  defp operands(%{operands: operands}, operation) do
    operands = Enum.map(operands, &number/1)

    cond do
      Enum.any?(operands, &(not match?(%Decimal{}, &1))) ->
        {:skip, :operand}

      # round/3 takes the exponent as places, so only a finite one.
      operation in [:round, :rescale] and not is_integer(List.last(operands).coef) ->
        {:skip, :operand}

      operation == :rescale and not Decimal.integer?(List.last(operands)) ->
        {:skip, :operand}

      true ->
        {:ok, operands}
    end
  end

  defp expected(%{result: result, conditions: conditions}, operation) do
    flags = conditions |> Enum.map(&Map.fetch!(@conditions, &1)) |> Enum.uniq() |> Enum.sort()

    cond do
      # decimal reports Conversion syntax by returning :error, without a flag.
      operation == :parse and "conversion_syntax" in conditions ->
        {:ok, {:conversion_syntax, List.delete(flags, :invalid_operation)}}

      # An undefined result.
      result == "?" ->
        {:skip, :result}

      true ->
        case number(result) do
          %Decimal{coef: coef} = num when operation == :compare and is_integer(coef) ->
            {:ok, {Decimal.to_integer(num), flags}}

          %Decimal{} = num ->
            {:ok, {value(num), flags}}

          _other ->
            {:skip, :result}
        end
    end
  end

  defp value(%Decimal{sign: sign, coef: :NaN}), do: {sign, :NaN}
  defp value(%Decimal{sign: sign, coef: :inf}), do: {sign, :inf}
  defp value(%Decimal{sign: sign, coef: coef, exp: exp}), do: {sign, coef, exp}
  defp value(:lt), do: -1
  defp value(:eq), do: 0
  defp value(:gt), do: 1
  defp value(other), do: other

  ## Known differences

  # Cases where decimal differs from the spec by design, by testcase id. They
  # are skipped.
  @known_differences [
    # rem/2 by zero returns 0 with :division_by_zero. The spec gives NaN with
    # Invalid operation.
    {:rem_by_zero, ~w(
       ddrem107 ddrem108 ddrem109 ddrem110 ddrem111 ddrem112 ddrem113 ddrem114 ddrem115
       ddrem116 ddrem119 ddrem120 ddrem121 ddrem122 ddrem123 ddrem124 ddrem204 ddrem205
       ddrem206 ddrem207 ddrem208 ddrem209 ddrem210 ddrem211 dqrem107 dqrem108 dqrem109
       dqrem110 dqrem111 dqrem112 dqrem113 dqrem114 dqrem115 dqrem116 dqrem119 dqrem120
       dqrem121 dqrem122 dqrem123 dqrem124 dqrem204 dqrem205 dqrem206 dqrem207 dqrem208
       dqrem209 dqrem210 dqrem211 remx107 remx108 remx109 remx110 remx111 remx112 remx113
       remx114 remx115 remx116 remx119 remx120 remx121 remx122 remx123 remx124 remx204
       remx205 remx206 remx207 remx208 remx209 remx210 remx211
     )},

    # compare/2 signals :invalid_operation and raises for a NaN operand even
    # when the signal isn't trapped. The spec returns NaN quietly.
    {:compare_nan, ~w(
       comx821 comx822 comx823 comx824 comx825 comx826 comx827 comx828 comx829 comx830
       comx831 comx832 comx833 comx834 comx835 comx836 comx837 comx838 comx839 comx840
       ddcom821 ddcom822 ddcom823 ddcom824 ddcom825 ddcom826 ddcom827 ddcom828 ddcom829
       ddcom830 ddcom831 ddcom832 ddcom833 ddcom834 ddcom835 ddcom836 ddcom837 ddcom838
       ddcom839 ddcom840 dqcom821 dqcom822 dqcom823 dqcom824 dqcom825 dqcom826 dqcom827
       dqcom828 dqcom829 dqcom830 dqcom831 dqcom832 dqcom833 dqcom834 dqcom835 dqcom836
       dqcom837 dqcom838 dqcom839 dqcom840
     )},

    # apply_context/1 is the spec's to-number, which keeps the sign of -0. The
    # spec's plus computes 0 + x, which is +0 except when rounding toward
    # -Infinity.
    {:plus_zero_sign, ~w(
       ddpls112 ddpls114 ddpls116 ddpls118 dqpls112 dqpls114 dqpls116 dqpls118 plux014
       plux015 plux016 plux017 plux018 plux120 plux121 plux122 plux123
     )},

    # parse/2 doesn't accept a NaN with a payload, which the spec's numeric
    # strings allow. NaN0 is NaN.
    {:nan_payload, ~w(
       basx712 ddbas712 dqbas712 dsbas712
     )}
  ]

  @known_difference_ids for {reason, ids} <- @known_differences,
                            id <- ids,
                            into: %{},
                            do: {id, reason}

  defp known_difference(id), do: Map.get(@known_difference_ids, id)

  ## Numbers

  # The spec's numeric strings, read into decimals without rounding. Signaling
  # NaNs and NaN payloads have no decimal equivalent.
  defp number(string) do
    cond do
      match = Regex.run(~r/^([+-]?)(?:(\d+)(?:\.(\d*))?|\.(\d+))(?:[eE]([+-]?\d+))?$/, string) ->
        finite(match)

      match = Regex.run(~r/^([+-]?)inf(?:inity)?$/i, string) ->
        %Decimal{sign: sign(match), coef: :inf}

      match = Regex.run(~r/^([+-]?)nan$/i, string) ->
        %Decimal{sign: sign(match), coef: :NaN}

      Regex.match?(~r/^[+-]?s?nan\d*$/i, string) ->
        :unsupported_nan

      true ->
        :invalid
    end
  end

  defp finite([_match, _sign | parts] = match) do
    {int, frac, exp} =
      case parts ++ List.duplicate("", 4 - length(parts)) do
        [int, frac, "", exp] -> {int, frac, exp}
        ["", "", frac, exp] -> {"", frac, exp}
      end

    exp = if exp == "", do: 0, else: String.to_integer(exp)

    %Decimal{
      sign: sign(match),
      coef: String.to_integer(int <> frac),
      exp: exp - byte_size(frac)
    }
  end

  defp sign([_match, "-" | _]), do: -1
  defp sign(_match), do: 1

  ## Reading testcase files

  defp parse_line(line) do
    line = String.trim(line)

    case tokens(line, [], nil) do
      [] ->
        :blank

      [id, operation | rest] = tokens ->
        if "->" in rest do
          {operands, ["->", result | conditions]} = Enum.split_while(rest, &(&1 != "->"))

          {:case,
           %{
             id: id,
             line: line,
             operation: String.downcase(operation),
             operands: operands,
             result: result,
             conditions: Enum.map(conditions, &String.downcase/1)
           }}
        else
          directive_line(Enum.join(tokens, " "))
        end

      tokens ->
        directive_line(Enum.join(tokens, " "))
    end
  end

  defp directive_line(line) do
    [key, value] = String.split(line, ":", parts: 2)
    {:directive, key |> String.trim() |> String.downcase(), String.trim(value)}
  end

  # Tokens are separated by spaces. A token in single or double quotes may
  # contain spaces and the quote doubled, and `--` outside quotes starts a
  # comment. `token` is the token being read, nil between tokens.
  defp tokens("", acc, token), do: Enum.reverse(push(acc, token))
  defp tokens("--" <> _comment, acc, token), do: Enum.reverse(push(acc, token))

  defp tokens(<<c, rest::binary>>, acc, token) when c in [?\s, ?\t],
    do: tokens(rest, push(acc, token), nil)

  defp tokens(<<quote, rest::binary>>, acc, token) when quote in [?', ?"] do
    {quoted, rest} = quoted(rest, quote, "")
    tokens(rest, acc, (token || "") <> quoted)
  end

  defp tokens(<<c, rest::binary>>, acc, token), do: tokens(rest, acc, <<token || ""::binary, c>>)

  defp push(acc, nil), do: acc
  defp push(acc, token), do: [token | acc]

  defp quoted(<<quote, quote, rest::binary>>, quote, acc),
    do: quoted(rest, quote, <<acc::binary, quote>>)

  defp quoted(<<quote, rest::binary>>, quote, acc), do: {acc, rest}
  defp quoted(<<c, rest::binary>>, quote, acc), do: quoted(rest, quote, <<acc::binary, c>>)

  defp directive(context, "precision", value),
    do: %{context | precision: String.to_integer(value)}

  defp directive(context, "rounding", value) do
    case String.downcase(value) do
      "05up" -> %{context | rounding: :round_05up}
      value -> %{context | rounding: Map.fetch!(@roundings, value)}
    end
  end

  defp directive(context, "maxexponent", value), do: %{context | emax: String.to_integer(value)}
  defp directive(context, "minexponent", value), do: %{context | emin: String.to_integer(value)}
  defp directive(context, "clamp", value), do: %{context | clamp: String.to_integer(value)}
  defp directive(context, "extended", value), do: %{context | extended: String.to_integer(value)}
  defp directive(context, key, _value) when key in ["version", "dectest"], do: context
end
