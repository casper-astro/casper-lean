/- Candidate streams and source-order scan states for the generated barrel. -/
import CasperLean.Blocks.BiplexCplxUnscramblerBarrel
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev BcbStream := Array (Option TV)
abbrev BcbOutputs := Array BcbStream

def bcbAt (out : BcbOutputs) (T q : ℕ) : BcbStream :=
  out[q]?.getD (Array.replicate (T+1) none)

def bcbInput (ins : Array BcbStream) (T k : ℕ) : BcbOutputs :=
  runBlockStreams ins T (.inport (k+1)) []

def bcbSlice (ins : Array BcbStream) (T : ℕ) : BcbOutputs :=
  runBlockStreams ins T (.sliceU 1 0 false) [bcbAt (bcbInput ins T 0) T 0]

def bcbSyncDelay (ins : Array BcbStream) (T : ℕ) : BcbOutputs :=
  runBlockStreams ins T (.delay 1 true) [bcbAt (bcbInput ins T 1) T 0]

def bcbMux (ins : Array BcbStream) (T : ℕ) (q : Bool) : BcbOutputs :=
  runBlockStreams ins T (.mux 2 1)
    [bcbAt (bcbSlice ins T) T 0,
     bcbAt (bcbInput ins T (if q then 3 else 2)) T 0,
     bcbAt (bcbInput ins T (if q then 2 else 3)) T 0]

def bcbValidDelay (ins : Array BcbStream) (T : ℕ) : BcbOutputs :=
  runBlockStreams ins T (.delay 1 true) [bcbAt (bcbInput ins T 4) T 0]

def bcbOut (ins : Array BcbStream) (T port : ℕ) (src : BcbOutputs) : BcbOutputs :=
  runBlockStreams ins T (.outport port) [bcbAt src T 0]

def bcbScanInitial (async : Bool) : RunState :=
  Array.replicate (if async then 14 else 11) none

def bcbScanOne (async : Bool) (ins : Array BcbStream) (T : ℕ) : RunState :=
  #[some (bcbInput ins T 0),some (bcbInput ins T 1),none,some (bcbSyncDelay ins T),
    some (bcbInput ins T 2),none,none,some (bcbInput ins T 3),none,none,
    some (bcbSlice ins T)] ++
  if async then #[some (bcbInput ins T 4),none,some (bcbValidDelay ins T)] else #[]

def bcbScanTwo (async : Bool) (ins : Array BcbStream) (T : ℕ) : RunState :=
  #[some (bcbInput ins T 0),some (bcbInput ins T 1),some (bcbOut ins T 1 (bcbSyncDelay ins T)),
    some (bcbSyncDelay ins T),some (bcbInput ins T 2),none,some (bcbMux ins T false),
    some (bcbInput ins T 3),none,some (bcbMux ins T true),some (bcbSlice ins T)] ++
  if async then #[some (bcbInput ins T 4),some (bcbOut ins T 4 (bcbValidDelay ins T)),
    some (bcbValidDelay ins T)] else #[]

def bcbScanThree (async : Bool) (ins : Array BcbStream) (T : ℕ) : RunState :=
  #[some (bcbInput ins T 0),some (bcbInput ins T 1),some (bcbOut ins T 1 (bcbSyncDelay ins T)),
    some (bcbSyncDelay ins T),some (bcbInput ins T 2),some (bcbOut ins T 2 (bcbMux ins T false)),
    some (bcbMux ins T false),some (bcbInput ins T 3),some (bcbOut ins T 3 (bcbMux ins T true)),
    some (bcbMux ins T true),some (bcbSlice ins T)] ++
  if async then #[some (bcbInput ins T 4),some (bcbOut ins T 4 (bcbValidDelay ins T)),
    some (bcbValidDelay ins T)] else #[]

/-- Actual computed source outputs in physical outport order. -/
def bcbOutputs (async : Bool) (ins : Array BcbStream) (T : ℕ) : BcbOutputs :=
  #[bcbAt (bcbOut ins T 1 (bcbSyncDelay ins T)) T 0,
    bcbAt (bcbOut ins T 2 (bcbMux ins T false)) T 0,
    bcbAt (bcbOut ins T 3 (bcbMux ins T true)) T 0] ++
  if async then #[bcbAt (bcbOut ins T 4 (bcbValidDelay ins T)) T 0] else #[]

end Casper.Blocks
