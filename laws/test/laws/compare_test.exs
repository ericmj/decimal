defmodule Decimal.CompareLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "compare" do
    cutoffs()
    termination_suffix &:lists.keysplit_1/8, ~LEAN"partial_fixpoint", recur: true
    termination_suffix &:lists.keysplit_2/8, ~LEAN"partial_fixpoint", recur: true
    termination_suffix &:lists.keymergel/4, ~LEAN"partial_fixpoint", recur: true
    termination_suffix &:lists.keymerge3_1/10, ~LEAN"partial_fixpoint", recur: true
    termination_suffix &:lists.rkeymerge3_1/10, ~LEAN"partial_fixpoint", recur: true
    termination_suffix &DecimalLaws.pow10/1, ~LEAN"partial_fixpoint"

    postlude [
      "shared/common",
      "shared/digits",
      "shared/context",
      "shared/context4",
      "shared/context1",
      "shared/finite",
      "shared/representable",
      "shared/pow10",
      "compare/postlude"
    ]

    law compare_value(x, y),
      requires: finite?(x) and finite?(y),
      ensures: Decimal.compare(decimal(x), decimal(y)) == value_compare(decimal(x), decimal(y)),
      proof: ~LEAN"""
      exact DecimalLaws.compare_value x y requires
      """

    law equal_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.equal?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) == :eq),
      proof: ~LEAN"""
      exact DecimalLaws.equal_compare x y requires
      """

    law lt_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.lt?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) == :lt),
      proof: ~LEAN"""
      exact DecimalLaws.lt_compare x y requires
      """

    law gt_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.gt?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) == :gt),
      proof: ~LEAN"""
      exact DecimalLaws.gt_compare x y requires
      """

    law lte_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.lte?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) != :gt),
      proof: ~LEAN"""
      exact DecimalLaws.lte_compare x y requires
      """

    law gte_compare(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.gte?(decimal(x), decimal(y)) == (Decimal.compare(decimal(x), decimal(y)) != :lt),
      proof: ~LEAN"""
      exact DecimalLaws.gte_compare x y requires
      """

    law compare_antisymmetric(x, y),
      requires: finite?(x) and finite?(y),
      ensures:
        Decimal.compare(decimal(x), decimal(y)) ==
          opposite(Decimal.compare(decimal(y), decimal(x))),
      proof: ~LEAN"""
      exact DecimalLaws.compare_antisymmetric x y requires
      """

    law compare_transitive(x, y, z),
      requires: finite?(x) and finite?(y) and finite?(z),
      ensures:
        not (Decimal.compare(decimal(x), decimal(y)) != :gt and
               Decimal.compare(decimal(y), decimal(z)) != :gt) or
          Decimal.compare(decimal(x), decimal(z)) != :gt,
      proof: ~LEAN"""
      exact DecimalLaws.compare_transitive x y z requires
      """

    law max_value(x, y),
      requires: representable?(x) and representable?(y),
      ensures:
        Decimal.max(decimal(x), decimal(y)) in [decimal(x), decimal(y)] and
          value_compare(Decimal.max(decimal(x), decimal(y)), decimal(x)) != :lt and
          value_compare(Decimal.max(decimal(x), decimal(y)), decimal(y)) != :lt,
      proof: ~LEAN"""
      exact DecimalLaws.max_value x y requires
      """

    law min_value(x, y),
      requires: representable?(x) and representable?(y),
      ensures:
        Decimal.min(decimal(x), decimal(y)) in [decimal(x), decimal(y)] and
          value_compare(Decimal.min(decimal(x), decimal(y)), decimal(x)) != :gt and
          value_compare(Decimal.min(decimal(x), decimal(y)), decimal(y)) != :gt,
      proof: ~LEAN"""
      exact DecimalLaws.min_value x y requires
      """

    law positive_value(x),
      requires: finite?(x),
      ensures:
        Decimal.positive?(decimal(x)) == (value_compare(decimal(x), %Decimal{coef: 0}) == :gt),
      proof: ~LEAN"""
      exact DecimalLaws.positive_value x requires
      """

    law negative_value(x),
      requires: finite?(x),
      ensures:
        Decimal.negative?(decimal(x)) == (value_compare(decimal(x), %Decimal{coef: 0}) == :lt),
      proof: ~LEAN"""
      exact DecimalLaws.negative_value x requires
      """

    law compare_threshold(x, y, t),
      requires: finite?(x) and finite?(y) and finite?(t) and elem(t, 0) == 1,
      ensures:
        Decimal.compare(decimal(x), decimal(y), decimal(t)) ==
          threshold_compare(decimal(x), decimal(y), decimal(t)),
      proof: ~LEAN"""
      exact DecimalLaws.compare_threshold x y t requires
      """

    law max_commutative(x, y),
      requires: representable?(x) and representable?(y),
      ensures: Decimal.max(decimal(x), decimal(y)) == Decimal.max(decimal(y), decimal(x)),
      proof: ~LEAN"""
      exact DecimalLaws.max_commutative x y requires
      """

    law min_commutative(x, y),
      requires: representable?(x) and representable?(y),
      ensures: Decimal.min(decimal(x), decimal(y)) == Decimal.min(decimal(y), decimal(x)),
      proof: ~LEAN"""
      exact DecimalLaws.min_commutative x y requires
      """
  end

  def opposite(:lt), do: :gt
  def opposite(:eq), do: :eq
  def opposite(:gt), do: :lt

  # Orders x - y against [-t, t], with all three aligned at their smallest
  # exponent.
  def threshold_compare(
        %Decimal{sign: sign1, coef: coef1, exp: exp1},
        %Decimal{sign: sign2, coef: coef2, exp: exp2},
        %Decimal{coef: coef3, exp: exp3}
      ) do
    exp = exp1 |> min(exp2) |> min(exp3)
    difference = sign1 * coef1 * pow10(exp1 - exp) - sign2 * coef2 * pow10(exp2 - exp)
    threshold = coef3 * pow10(exp3 - exp)

    cond do
      difference > threshold -> :gt
      difference < -threshold -> :lt
      true -> :eq
    end
  end
end
