import CasperLean.Blocks.FreezeCounter

open Casper.Blocks.FreezeCounter in
#eval (do
  for w in [0, 1, 5, 6] do
    IO.println ((Lean.Json.mkObj [
      ("width", Lean.toJson w), ("drawing", (drawing w).toJson)]).compress) : IO Unit)
