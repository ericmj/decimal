defmodule DecimalLaws.MixProject do
  use Mix.Project

  def project do
    [
      app: :decimal_laws,
      version: "0.1.0",
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      deps: deps()
    ]
  end

  defp elixirc_paths(:test), do: ["lib", "test/support"]
  defp elixirc_paths(_), do: ["lib"]

  defp deps do
    [
      {:decimal, path: ".."},
      {:lynx, github: "josevalim/lynx", ref: "fbd65b95fedb0191db9398862511c1df5b55f778"}
    ]
  end
end
