defmodule DecimalLaws.MixProject do
  use Mix.Project

  def project do
    [
      app: :decimal_laws,
      version: "0.1.0",
      elixir: "~> 1.18",
      deps: deps()
    ]
  end

  defp deps do
    [
      {:decimal, path: ".."},
      {:lynx, github: "josevalim/lynx", ref: "3831b18891e1ac48dff25ae0f3874438b13b0311"}
    ]
  end
end
