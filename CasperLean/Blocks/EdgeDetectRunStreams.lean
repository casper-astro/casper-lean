/- Exact optional streams of the source edge detector's five primitive nodes. -/
import CasperLean.Blocks.EdgeDetectRunStructure
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Physical input prefix; absent samples and their per-cycle types are retained. -/
def edgeDetectRunInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inport 1) [])[0]?.getD (Array.replicate (T+1) none)

def edgeDetectRunDelay (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.delay 1 false) [edgeDetectRunInput ins T])[0]?.getD
    (Array.replicate (T+1) none)

def edgeDetectRunInvert (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inverter 0) [edgeDetectRunInput ins T])[0]?.getD
    (Array.replicate (T+1) none)

/-- The original logical node consumes the inverter first and the delayed input
second. The delay retains its actual current-input gate and startup type. -/
def edgeDetectRunStream (kind : EdgeKind) (activeHigh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.logical (edgeDetectLogic kind activeHigh) 2 0)
    [edgeDetectRunInvert ins T,edgeDetectRunDelay ins T])[0]?.getD
      (Array.replicate (T+1) none)

end Casper.Blocks
