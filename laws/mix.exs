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
      {:lynx, github: "josevalim/lynx", ref: "035cfe84d5bdd35ef115420f2d1d12138efb25d2"}
    ]
  end
end
