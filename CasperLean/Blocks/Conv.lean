/-
  Static casper_library_misc/conv, SID 29, m2025a at
  a56efef5066d816749dc5829c07173ad4dae4bdf.
  The SLX has no initializer or mask parameters. The nodes below are ordered
  topologically; their names, primitives, ports, and seven wires reproduce
  simulink/systems/system_29.xml in casper_library/casper_library_misc.slx.
  This is not the adjacent convert block or xps_library/ADCs/conv.
-/
import CasperLean.Core.Netlist

namespace Casper.Blocks.Conv
open Casper.HW

inductive Node | input | high | invert | low | pack | cast | output
  deriving DecidableEq, Repr

/-- The complete static drawing: two slices, inverter, concat, reinterpret,
and the sole input/output ports. No child semantic callback is assumed. -/
def drawing : Netlist Node where
  blocks := [(.input, .inport 1), (.high, .sliceU 1 0 false),
    (.invert, .inverter 0), (.low, .sliceL 7 0 false),
    (.pack, .concat 2), (.cast, .reinterpret .signed 7), (.output, .outport 1)]
  wires := [⟨.input, 1, .high, 1⟩, ⟨.input, 1, .low, 1⟩,
    ⟨.high, 1, .invert, 1⟩, ⟨.invert, 1, .pack, 1⟩,
    ⟨.low, 1, .pack, 2⟩, ⟨.pack, 1, .cast, 1⟩,
    ⟨.cast, 1, .output, 1⟩]
  name
    | .input => "In1" | .high => "Slice" | .invert => "Inverter"
    | .low => "Slice1" | .pack => "Concat" | .cast => "Reinterpret"
    | .output => "Out1"

/-- Public executable entry point: the existing optimized Netlist.run. -/
def run (ins : Array (Array (Option TV))) (T : ℕ) := drawing.run ins T

end Casper.Blocks.Conv
