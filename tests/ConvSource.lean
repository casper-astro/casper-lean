import CasperLean.Blocks.Conv

-- Export the actual executable drawing, without substituting a reference graph.
#eval IO.println ("CONV_SOURCE_JSON:" ++ Casper.Blocks.Conv.drawing.toJson.compress)
