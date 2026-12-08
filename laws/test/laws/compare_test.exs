defmodule Decimal.CompareLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "compare" do
    cutoffs()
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
  end

  def opposite(:lt), do: :gt
  def opposite(:eq), do: :eq
  def opposite(:gt), do: :lt
end
