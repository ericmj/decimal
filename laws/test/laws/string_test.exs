defmodule Decimal.StringLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  # Integers below this bound print within the default `to_string/2`
  # :max_digits of 6179; an integer of more digits raises instead.
  @to_string_limit Integer.pow(10, 6178)

  laws "string" do
    cutoffs()
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.integer_to_decimal_iodata/3, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.do_to_string/2, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.StringLawsTest.trailing_zeros/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/finite",
      "shared/pow10",
      "string/postlude"
    ]

    law parse_to_string(x),
      requires: finite?(x) and elem(x, 1) < max_coef() and abs(elem(x, 2)) <= 6144,
      ensures: Decimal.parse(Decimal.to_string(decimal(x))) == {decimal(x), ""},
      proof: ~LEAN"""
      exact DecimalLaws.parse_to_string x requires
      """

    law parse_to_string_raw(x),
      requires: finite?(x) and elem(x, 1) < max_coef() and abs(elem(x, 2)) <= 6144,
      ensures: Decimal.parse(Decimal.to_string(decimal(x), :raw)) == {decimal(x), ""},
      proof: ~LEAN"""
      exact DecimalLaws.parse_to_string_raw x requires
      """

    law parse_to_string_normal(x),
      requires:
        finite?(x) and elem(x, 1) < max_coef() and elem(x, 2) <= 0 and elem(x, 2) >= -6144,
      ensures: Decimal.parse(Decimal.to_string(decimal(x), :normal)) == {decimal(x), ""},
      proof: ~LEAN"""
      exact DecimalLaws.parse_to_string_normal x requires
      """

    law parse_well_formed(sign, int, dot, frac, exp, rest),
      requires: syntax?(sign, int, dot, frac, exp, rest) and within_limits?(int, frac, exp),
      ensures:
        Decimal.parse(text(sign, int, dot, frac, exp, rest)) ==
          {expected(sign, int, frac, exp), rest},
      proof: ~LEAN"""
      exact DecimalLaws.parse_well_formed sign int dot frac exp rest requires
      """

    law parse_too_many_digits(sign, int, frac, exp, rest),
      requires:
        syntax?(sign, int, true, frac, exp, rest) and frac != "" and
          significant(int <> frac) > 34,
      ensures: Decimal.parse(text(sign, int, true, frac, exp, rest)) == :error,
      proof: ~LEAN"""
      exact DecimalLaws.parse_too_many_digits sign int frac exp rest requires
      """

    law parse_exponent_too_large(sign, int, dot, frac, exp, rest),
      requires:
        syntax?(sign, int, dot, frac, exp, rest) and significant(int <> frac) <= 34 and
          abs(exponent(exp) - byte_size(frac)) > 6144,
      ensures: Decimal.parse(text(sign, int, dot, frac, exp, rest)) == :error,
      proof: ~LEAN"""
      exact DecimalLaws.parse_exponent_too_large sign int dot frac exp rest requires
      """

    law parse_integer_trailing_zeros(sign, int, dot, exp, rest),
      requires: syntax?(sign, int, dot, "", exp, rest) and significant(int) > 34,
      ensures:
        Decimal.parse(text(sign, int, dot, "", exp, rest)) ==
          trailing_zeros_expected(sign, int, exp, rest),
      proof: ~LEAN"""
      exact DecimalLaws.parse_integer_trailing_zeros sign int dot exp rest requires
      """

    law parse_to_string_normal_value(x),
      requires: finite?(x) and elem(x, 1) < max_coef() and elem(x, 2) > 0 and elem(x, 2) <= 6144,
      ensures: same_value?(Decimal.parse(Decimal.to_string(decimal(x), :normal)), x),
      proof: ~LEAN"""
      exact DecimalLaws.parse_to_string_normal_value x requires
      """

    law parse_infinity(sign, text),
      requires: sign in ["", "+", "-"] and is_binary(text) and prefix?(text, "inf"),
      ensures:
        Decimal.parse(sign <> text) ==
          {special(sign, :inf), drop(text, if(prefix?(text, "infinity"), do: 8, else: 3))},
      proof: ~LEAN"""
      exact DecimalLaws.parse_infinity sign text requires
      """

    law parse_nan(sign, text),
      requires: sign in ["", "+", "-"] and is_binary(text) and prefix?(text, "nan"),
      ensures: Decimal.parse(sign <> text) == {special(sign, :NaN), drop(text, 3)},
      proof: ~LEAN"""
      exact DecimalLaws.parse_nan sign text requires
      """

    law parse_letter_error(sign, text),
      requires:
        sign in ["", "+", "-"] and is_binary(text) and starts_with_letter?(text) and
          not prefix?(text, "inf") and not prefix?(text, "nan"),
      ensures: Decimal.parse(sign <> text) == :error,
      proof: ~LEAN"""
      exact DecimalLaws.parse_letter_error sign text requires
      """

    law new_to_string(x),
      requires: finite?(x) and elem(x, 1) < max_coef() and abs(elem(x, 2)) <= 6144,
      ensures: Decimal.new(Decimal.to_string(decimal(x))) == decimal(x),
      proof: ~LEAN"""
      exact DecimalLaws.new_to_string x requires
      """

    law to_string_integer(i),
      requires: is_integer(i) and abs(i) < @to_string_limit,
      ensures:
        Decimal.to_string(Decimal.new(i)) == Integer.to_string(i) and
          Decimal.to_string(Decimal.new(i), :normal) == Integer.to_string(i),
      proof: ~LEAN"""
      exact DecimalLaws.to_string_integer i requires
      """

    law new_integer_string(i),
      requires: is_integer(i) and abs(i) < max_coef(),
      ensures: Decimal.new(Integer.to_string(i)) == Decimal.new(i),
      proof: ~LEAN"""
      exact DecimalLaws.new_integer_string i requires
      """

    law cast_integer(i),
      requires: is_integer(i),
      ensures:
        Decimal.cast(i) == if(abs(i) < max_coef(), do: {:ok, Decimal.new(i)}, else: :error),
      proof: ~LEAN"""
      exact DecimalLaws.cast_integer i requires
      """

    law cast_decimal(x),
      requires: finite?(x),
      ensures:
        Decimal.cast(decimal(x)) ==
          if(elem(x, 1) < max_coef() and abs(elem(x, 2)) <= 6144,
            do: {:ok, decimal(x)},
            else: :error
          ),
      proof: ~LEAN"""
      exact DecimalLaws.cast_decimal x requires
      """

    law new_fields(x),
      requires: finite?(x),
      ensures: Decimal.new(elem(x, 0), elem(x, 1), elem(x, 2)) == decimal(x),
      proof: ~LEAN"""
      exact DecimalLaws.new_fields x requires
      """
  end

  # The text of a number: an optional sign, integer digits, an optional point
  # and fraction digits, an optional exponent `{marker, sign, digits}`, and the
  # rest of the input.
  def text(sign, int, dot, frac, exp, rest),
    do: sign <> int <> if(dot, do: ".", else: "") <> frac <> exponent_text(exp) <> rest

  # The text parse/1 reads as a number: some digit, a fraction only after a
  # point, and a rest that can't continue the number.
  def syntax?(sign, int, dot, frac, exp, rest),
    do:
      sign in ["", "+", "-"] and digits?(int) and is_boolean(dot) and digits?(frac) and
        (dot or frac == "") and int <> frac != "" and exponent?(exp) and rest?(rest)

  # The default limits: at most 34 significant digits and an exponent of at
  # most 6144 in absolute value.
  def within_limits?(int, frac, exp),
    do: significant(int <> frac) <= 34 and abs(exponent(exp) - byte_size(frac)) <= 6144

  def expected(sign, int, frac, exp) do
    %Decimal{
      sign: if(sign == "-", do: -1, else: 1),
      coef: value(int <> frac, 0),
      exp: exponent(exp) - byte_size(frac)
    }
  end

  # An integer of more than 34 significant digits parses after its trailing
  # zeros, at most 6144 of them, move into the exponent, if that leaves at most
  # 34 digits and an exponent of at most 6144 in absolute value. Integers of
  # more than 6178 significant digits are rejected before the zeros are counted.
  def trailing_zeros_expected(sign, int, exp, rest) do
    zeros = min(trailing_zeros(value(int, 0)), 6144)
    exp = exponent(exp) + zeros

    if significant(int) <= 6178 and significant(int) - zeros <= 34 and abs(exp) <= 6144 do
      coef = div(value(int, 0), pow10(zeros))
      {%Decimal{sign: if(sign == "-", do: -1, else: 1), coef: coef, exp: exp}, rest}
    else
      :error
    end
  end

  def trailing_zeros(n) when n > 0 and rem(n, 10) == 0, do: 1 + trailing_zeros(div(n, 10))
  def trailing_zeros(_n), do: 0

  # Parsed to the whole input, with the sign and exact value of `x`.
  def same_value?({%Decimal{sign: sign} = parsed, ""}, {sign, _coef, _exp} = x),
    do: value_compare(parsed, decimal(x)) == :eq

  def same_value?(_parsed, _x), do: false

  # Whether `text` starts with `word`, ignoring the case of ASCII letters.
  def prefix?(_text, <<>>), do: true

  def prefix?(<<byte, text::binary>>, <<letter, word::binary>>),
    do: ascii_lower(byte) == letter and prefix?(text, word)

  def prefix?(_text, _word), do: false

  def ascii_lower(byte) when byte in ?A..?Z, do: byte + 32
  def ascii_lower(byte), do: byte

  # The first letter of "inf" or "nan" in either case.
  def starts_with_letter?(<<byte, _::binary>>), do: byte in [?i, ?I, ?n, ?N]
  def starts_with_letter?(_text), do: false

  def special(sign, coef), do: %Decimal{sign: if(sign == "-", do: -1, else: 1), coef: coef}

  def drop(text, count), do: binary_part(text, count, byte_size(text) - count)

  def digits?(<<>>), do: true
  def digits?(<<digit, rest::binary>>) when digit in ?0..?9, do: digits?(rest)
  def digits?(_), do: false

  def value(<<>>, acc), do: acc
  def value(<<digit, rest::binary>>, acc), do: value(rest, acc * 10 + digit - ?0)

  def significant(<<?0, rest::binary>>), do: significant(rest)
  def significant(digits), do: byte_size(digits)

  def exponent(nil), do: 0
  def exponent({_marker, "-", digits}), do: -value(digits, 0)
  def exponent({_marker, _sign, digits}), do: value(digits, 0)

  def exponent_text(nil), do: ""
  def exponent_text({marker, sign, digits}), do: marker <> sign <> digits

  def exponent?(nil), do: true

  def exponent?({marker, sign, digits}),
    do: marker in ["e", "E"] and sign in ["", "+", "-"] and digits?(digits) and digits != ""

  def exponent?(_), do: false

  def rest?(<<>>), do: true
  def rest?(<<byte, _::binary>>), do: byte not in ?0..?9 and byte not in [?., ?e, ?E]
  def rest?(_), do: false
end
