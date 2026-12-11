defmodule Decimal.SpecialsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "specials" do
    cutoffs()
    termination_suffix &Decimal.trailing_zeros_at_least?/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/context4",
      "shared/context1",
      "shared/finite",
      "specials/postlude"
    ]

    law nan_add(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures:
        Decimal.add(nan(s), decimal(x)) == nan(s) and Decimal.add(decimal(x), nan(s)) == nan(s),
      proof: ~LEAN"""
      exact DecimalLaws.nan_add s x requires
      """

    law nan_sub(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures:
        Decimal.sub(nan(s), decimal(x)) == nan(s) and Decimal.sub(decimal(x), nan(s)) == nan(s),
      proof: ~LEAN"""
      exact DecimalLaws.nan_sub s x requires
      """

    law nan_mult(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures:
        Decimal.mult(nan(s), decimal(x)) == nan(s) and Decimal.mult(decimal(x), nan(s)) == nan(s),
      proof: ~LEAN"""
      exact DecimalLaws.nan_mult s x requires
      """

    law nan_div(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures:
        Decimal.div(nan(s), decimal(x)) == nan(s) and Decimal.div(decimal(x), nan(s)) == nan(s),
      proof: ~LEAN"""
      exact DecimalLaws.nan_div s x requires
      """

    law nan_max_min(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures:
        Decimal.max(nan(s), decimal(x)) == Decimal.apply_context(decimal(x)) and
          Decimal.max(decimal(x), nan(s)) == Decimal.apply_context(decimal(x)) and
          Decimal.min(nan(s), decimal(x)) == Decimal.apply_context(decimal(x)) and
          Decimal.min(decimal(x), nan(s)) == Decimal.apply_context(decimal(x)),
      proof: ~LEAN"""
      exact DecimalLaws.nan_max_min s x requires
      """

    law nan_nan_max_min(s, t),
      requires: s in [1, -1] and t in [1, -1],
      ensures: Decimal.max(nan(s), nan(t)) == nan(s) and Decimal.min(nan(s), nan(t)) == nan(s),
      proof: ~LEAN"""
      exact DecimalLaws.nan_nan_max_min s t requires
      """

    law infinity_add(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures:
        Decimal.add(infinity(s), decimal(x)) == infinity(s) and
          Decimal.add(decimal(x), infinity(s)) == infinity(s),
      proof: ~LEAN"""
      exact DecimalLaws.infinity_add s x requires
      """

    law infinity_mult(s, x),
      requires: s in [1, -1] and finite?(x) and elem(x, 1) != 0,
      ensures:
        infinite?(Decimal.mult(infinity(s), decimal(x)), s * elem(x, 0)) and
          infinite?(Decimal.mult(decimal(x), infinity(s)), s * elem(x, 0)),
      proof: ~LEAN"""
      exact DecimalLaws.infinity_mult s x requires
      """

    law infinity_compare(x),
      requires: finite?(x),
      ensures:
        Decimal.compare(infinity(1), decimal(x)) == :gt and
          Decimal.compare(infinity(-1), decimal(x)) == :lt and
          Decimal.compare(decimal(x), infinity(1)) == :lt and
          Decimal.compare(decimal(x), infinity(-1)) == :gt,
      proof: ~LEAN"""
      exact DecimalLaws.infinity_compare x requires
      """

    law nan_equal(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures: not Decimal.equal?(nan(s), decimal(x)) and not Decimal.equal?(decimal(x), nan(s)),
      proof: ~LEAN"""
      exact DecimalLaws.nan_equal s x requires
      """

    law nan_order(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures:
        not Decimal.lt?(nan(s), decimal(x)) and not Decimal.lt?(decimal(x), nan(s)) and
          not Decimal.gt?(nan(s), decimal(x)) and not Decimal.gt?(decimal(x), nan(s)) and
          not Decimal.lte?(nan(s), decimal(x)) and not Decimal.lte?(decimal(x), nan(s)) and
          not Decimal.gte?(nan(s), decimal(x)) and not Decimal.gte?(decimal(x), nan(s)),
      proof: ~LEAN"""
      exact DecimalLaws.nan_order s x requires
      """

    law special_predicates(s, x),
      requires: s in [1, -1] and finite?(x),
      ensures:
        Decimal.nan?(nan(s)) and not Decimal.nan?(decimal(x)) and not Decimal.nan?(infinity(s)) and
          Decimal.inf?(infinity(s)) and not Decimal.inf?(decimal(x)) and not Decimal.inf?(nan(s)) and
          not Decimal.integer?(nan(s)) and not Decimal.integer?(infinity(s)),
      proof: ~LEAN"""
      exact DecimalLaws.special_predicates s x requires
      """

    law special_signs(s),
      requires: s in [1, -1],
      ensures:
        Decimal.negate(nan(s)) == nan(s) and Decimal.negate(infinity(s)) == infinity(-s) and
          Decimal.abs(infinity(s)) == infinity(1) and Decimal.abs(nan(s)) == nan(s) and
          not Decimal.positive?(nan(s)) and not Decimal.negative?(nan(s)) and
          Decimal.positive?(infinity(1)) and Decimal.negative?(infinity(-1)),
      proof: ~LEAN"""
      exact DecimalLaws.special_signs s requires
      """
  end

  def nan(sign), do: %Decimal{sign: sign, coef: :NaN}

  def infinity(sign), do: %Decimal{sign: sign, coef: :inf}

  def infinite?(%Decimal{sign: sign, coef: :inf}, sign), do: true
  def infinite?(_num, _sign), do: false
end
