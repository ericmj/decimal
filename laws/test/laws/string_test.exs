defmodule Decimal.StringLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import DecimalLaws

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 1_800_000

  laws "string" do
    cutoffs()
    termination_suffix &Decimal.strip_trailing_zeros/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.strip_trailing_zeros_one/2, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.integer_to_decimal_iodata/3, ~LEAN"partial_fixpoint"
    termination_suffix &Decimal.do_to_string/2, ~LEAN"partial_fixpoint"

    postlude ["shared/common", "shared/digits", "shared/finite", "string/postlude"]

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
  end
end
