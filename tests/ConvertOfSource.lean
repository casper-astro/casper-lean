/-
Source-check driver for the resolved `convert_of` configuration and the actual
public graph drawing. This driver exports data; it is not a source-compiler
correctness theorem. Invalid integer configurations remain visible as diagnostics.
-/
import CasperLean.Blocks.ConvertOfConfig

open Lean Casper.ConvertOfFamily

namespace ConvertOfSource

def configJson (c : Config) : Json := Json.mkObj [
  ("wi", toJson c.wi), ("bi", toJson c.bi),
  ("wo", toJson c.wo), ("bo", toJson c.bo),
  ("latency", toJson c.latency),
  ("quantization", toJson c.quantization.sourceToken),
  ("overflow", toJson c.overflow.sourceToken)]

def className : ConfigClass → String
  | .negativeInput => "negativeInput"
  | .negativeOutput => "negativeOutput"
  | .empty => "empty"
  | .formatWidth => "formatWidth"
  | .inputPoint => "inputPoint"
  | .outputPoint => "outputPoint"
  | .negativeLatency => "negativeLatency"
  | .productive => "productive"

def quantizations : List Quantization := [.truncate, .nearestAway, .nearestEven]
def overflows : List Overflow := [.wrap, .saturate, .flagError]

def patterns : List (Int × Int × Int × Int) := [
  (8,3,5,2),(8,3,9,4),(8,3,8,3),(4,0,1,0),(1,0,1,0),(1,0,3,1),
  (4,3,3,2),(4,1,2,0),(8,0,4,4),(8,2,4,4),(2,2,1,0),(1,1,1,0),
  (4096,4096,1,0),(4096,1,4095,0),(4096,0,4096,4096),(2,2,2,1)]

def validProbes : List Config := patterns.flatMap fun (wi, bi, wo, bo) =>
  ([0, 1, 3] : List Int).flatMap fun latency =>
    quantizations.flatMap fun quantization =>
      overflows.map fun overflow =>
        { wi, bi, wo, bo, latency, quantization, overflow }

def boundaryProbes : List Config := [
  {}, {wi := 0,wo := -4}, {wi := -4,wo := 0}, {wi := 0,wo := 4097,latency := -1},
  {wi := 4097,wo := 0}, {wi := 1,bi := 0,wo := 4097}, {wi := 4097},
  {wi := 3,bi := -1}, {wi := 1,bi := 2}, {wi := 3,bo := -1},
  {wi := 3,bo := 9}, {wi := 4,latency := -1}]

def graphJson (g : Graph) : Json := Json.mkObj [
  ("blocks",toJson (g.nodes.map fun n =>
    Json.mkObj [("name",toJson n.id.label),("kind",toJson n.op.recipe.1),
      ("params",toJson n.op.recipe.2),("position",toJson n.position)])),
  ("wires",toJson (g.wires.map fun (src,dst,port) => [src.label ++ "/1",dst.label ++ "/" ++ toString port]))]

def probeJson (c : Config) : Json := Json.mkObj [
  ("config", configJson c), ("class", toJson (className (classify c))),
  ("graph", graphJson (generated c))]

def exportJson : Json := Json.mkObj [
  ("defaults", configJson {}),
  ("quantizations", toJson (quantizations.map Quantization.sourceToken)),
  ("overflows", toJson (overflows.map Overflow.sourceToken)),
  ("probes", Json.arr ((validProbes ++ boundaryProbes).map probeJson).toArray)]

end ConvertOfSource

#eval IO.println ("CONVERT_OF_SOURCE_JSON:" ++ ConvertOfSource.exportJson.compress)
