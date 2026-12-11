defmodule Decimal.NormalizeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "normalize" do
    cutoffs()
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"
    termination_suffix &DecimalLaws.digits/1, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.NormalizeLawsTest.stripped/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/context4",
      "shared/context1",
      "shared/strip",
      "shared/finite",
      "shared/representable",
      "shared/pow10",
      "shared/rounded",
      "shared/context_any",
      "normalize/postlude"
    ]

    law normalize_value(x),
      requires: representable?(x),
      ensures: value_compare(Decimal.normalize(decimal(x)), decimal(x)) == :eq,
      proof: ~LEAN"""
      exact DecimalLaws.normalize_value x requires
      """

    law normalize_canonical(x),
      requires: representable?(x),
      ensures: canonical?(Decimal.normalize(decimal(x)), elem(x, 0)),
      proof: ~LEAN"""
      exact DecimalLaws.normalize_canonical x requires
      """

    law normalize_idempotent(x),
      requires: representable?(x),
      ensures: Decimal.normalize(Decimal.normalize(decimal(x))) == Decimal.normalize(decimal(x)),
      proof: ~LEAN"""
      exact DecimalLaws.normalize_idempotent x requires
      """

    law normalize_rounded(x),
      requires: finite?(x) and normal?(rounded(x)),
      ensures: Decimal.normalize(decimal(x)) == decimal(stripped(rounded(x))),
      proof: ~LEAN"""
      exact DecimalLaws.normalize_rounded x requires
      """

    law normalize_idempotent_rounded(x),
      requires: finite?(x) and normal?(rounded(x)),
      ensures: Decimal.normalize(Decimal.normalize(decimal(x))) == Decimal.normalize(decimal(x)),
      proof: ~LEAN"""
      exact DecimalLaws.normalize_idempotent_rounded x requires
      """

    law negate_representable(x),
      requires: representable?(x),
      ensures: Decimal.negate(decimal(x)) == decimal(negated(x)),
      proof: ~LEAN"""
      exact DecimalLaws.negate_representable x requires
      """

    law abs_representable(x),
      requires: representable?(x),
      ensures: Decimal.abs(decimal(x)) == decimal(absolute(x)),
      proof: ~LEAN"""
      exact DecimalLaws.abs_representable x requires
      """

    law normalize_unique(x, y),
      requires: representable?(x) and representable?(y) and elem(x, 1) != 0 and elem(y, 1) != 0,
      ensures:
        Decimal.normalize(decimal(x)) == Decimal.normalize(decimal(y)) ==
          (value_compare(decimal(x), decimal(y)) == :eq),
      proof: ~LEAN"""
      exact DecimalLaws.normalize_unique x y requires
      """

    law apply_context_representable(x),
      requires: representable?(x),
      ensures: Decimal.apply_context(decimal(x)) == decimal(x),
      proof: ~LEAN"""
      exact DecimalLaws.apply_context_representable x requires
      """

    law normalize_flags(x),
      requires: finite?(x),
      ensures: elem(normalized(decimal(x)), 1) == elem(context_applied(decimal(x)), 1),
      proof: ~LEAN"""
      exact DecimalLaws.normalize_flags x requires
      """

    law normalize_clamped_zero(s, e),
      requires: s in [1, -1] and is_integer(e) and (e < -6176 or e > 6144),
      ensures: normalized(decimal({s, 0, e})) == {decimal({s, 0, 0}), [:clamped]},
      proof: ~LEAN"""
      exact DecimalLaws.normalize_clamped_zero s e requires
      """
  end

  # `Decimal.normalize/1` of the decimal in the default context without flags,
  # and the context flags it leaves.
  def normalized(num) do
    Decimal.Context.set(%Decimal.Context{})
    result = Decimal.normalize(num)
    {result, Decimal.Context.get().flags}
  end

  # `Decimal.apply_context/1` of the decimal in the default context without
  # flags, and the context flags it leaves.
  def context_applied(num) do
    Decimal.Context.set(%Decimal.Context{})
    result = Decimal.apply_context(num)
    {result, Decimal.Context.get().flags}
  end

  # Zero has exponent 0 and any other coefficient has no trailing zero.
  def canonical?(%Decimal{sign: sign, coef: coef, exp: exp}, sign),
    do: (coef == 0 and exp == 0) or (is_integer(coef) and rem(coef, 10) != 0)

  def canonical?(_num, _sign), do: false

  # The decimal with its trailing zeros moved into the exponent, and zero with
  # exponent 0.
  def stripped({sign, 0, _exp}), do: {sign, 0, 0}

  def stripped({sign, coef, exp}) when rem(coef, 10) == 0,
    do: stripped({sign, div(coef, 10), exp + 1})

  def stripped(num), do: num

  # Negating a zero gives +0 in the default context, which rounds half up.
  def negated({_sign, 0, exp}), do: {1, 0, exp}
  def negated({sign, coef, exp}), do: {-sign, coef, exp}

  def absolute({_sign, coef, exp}), do: {1, coef, exp}
end
