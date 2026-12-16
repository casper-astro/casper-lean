/- Exact optional streams of the quarter-cycle address/negation translator. -/
import CasperLean.Blocks.CosinRunQuarterStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunQuarterPad : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .pad) []

def cosinRunQuarterFluff : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .fluff) [cosinRunAt (cosinRunQuarterPad p q ins T) T 0, cosinRunInput ins T 0]

def cosinRunQuarterQuadrant : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .quadrant) [cosinRunAt (cosinRunQuarterFluff p q ins T) T 0]

def cosinRunQuarterOffset : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .dirOff) []

def cosinRunQuarterShift : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .addSub5) [cosinRunAt (cosinRunQuarterOffset p q ins T) T 0, cosinRunAt (cosinRunQuarterQuadrant p q ins T) T 0]

def cosinRunQuarterLookup : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .lookup) [cosinRunAt (cosinRunQuarterFluff p q ins T) T 0]

def cosinRunQuarterConcat : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .concat) [cosinRunAt (cosinRunQuarterShift p q ins T) T 0, cosinRunAt (cosinRunQuarterLookup p q ins T) T 0]

def cosinRunQuarterSlice : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .newAdd) [cosinRunAt (cosinRunQuarterConcat p q ins T) T 0]

def cosinRunQuarterAddDelay : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .delay14) [cosinRunAt (cosinRunQuarterSlice p q ins T) T 0]

def cosinRunQuarterBackwards : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .backwards) [cosinRunAt (cosinRunQuarterShift p q ins T) T 0]
def cosinRunQuarterEndpoint : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .const4) []
def cosinRunQuarterReflected : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .addSub)
    [cosinRunAt (cosinRunQuarterEndpoint p q ins T) T 0,cosinRunAt (cosinRunQuarterSlice p q ins T) T 0]
def cosinRunQuarterSelectDelay : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .delay13) [cosinRunAt (cosinRunQuarterBackwards p q ins T) T 0]
def cosinRunQuarterMux : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .mux)
    [cosinRunAt (cosinRunQuarterSelectDelay p q ins T) T 0,
     cosinRunAt (cosinRunQuarterAddDelay p q ins T) T 0,
     cosinRunAt (cosinRunQuarterReflected p q ins T) T 0]

def cosinRunQuarterConvert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .convert2) [cosinRunAt (cosinRunQuarterMux p q ins T) T 0]

def cosinRunQuarterInvert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .invert) [cosinRunAt (cosinRunQuarterShift p q ins T) T 0]

def cosinRunQuarterFlag : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .delay2) [cosinRunAt (cosinRunQuarterInvert p q ins T) T 0]

def cosinRunQuarterMisc : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterPrims p q .delay1) [cosinRunInput ins T 1]

/-- Physical output ports: negate, address, miscellaneous input. -/
def cosinRunQuarterStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunQuarterFlag p q ins T) T 0,
    cosinRunAt (cosinRunQuarterConvert p q ins T) T 0,
    cosinRunAt (cosinRunQuarterMisc p q ins T) T 0]

def cosinRunQuarterValue : AC → Array (Array (Option TV))
  | .theta => #[cosinRunInput ins T 0] | .misci => #[cosinRunInput ins T 1]
  | .pad => cosinRunQuarterPad p q ins T
  | .fluff => cosinRunQuarterFluff p q ins T
  | .quadrant => cosinRunQuarterQuadrant p q ins T
  | .dirOff => cosinRunQuarterOffset p q ins T
  | .addSub5 => cosinRunQuarterShift p q ins T
  | .lookup => cosinRunQuarterLookup p q ins T
  | .concat => cosinRunQuarterConcat p q ins T
  | .newAdd => cosinRunQuarterSlice p q ins T
  | .delay14 => cosinRunQuarterAddDelay p q ins T
  | .delay13 => cosinRunQuarterSelectDelay p q ins T
  | .convert2 => cosinRunQuarterConvert p q ins T
  | .backwards => cosinRunQuarterBackwards p q ins T
  | .const4 => cosinRunQuarterEndpoint p q ins T
  | .addSub => cosinRunQuarterReflected p q ins T
  | .mux => cosinRunQuarterMux p q ins T
  | .invert => cosinRunQuarterInvert p q ins T
  | .delay2 => cosinRunQuarterFlag p q ins T
  | .delay1 => cosinRunQuarterMisc p q ins T
  | .add => #[cosinRunAt (cosinRunQuarterConvert p q ins T) T 0]
  | .negate => #[cosinRunAt (cosinRunQuarterFlag p q ins T) T 0]
  | .misco => #[cosinRunAt (cosinRunQuarterMisc p q ins T) T 0] | _ => #[]

theorem cosinRunQuarterValue_equation (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    cosinRunQuarterValue p q ins T key = runBlockStreams ins T (cosinRunQuarterPrims p q key)
      ((cosinRunQuarterDeps key).map fun v => cosinRunAt (cosinRunQuarterValue p q ins T v.1) T (v.2-1)) := by
  cases key <;> simp [cosinRunQuarterNodes] at hk
  all_goals rfl

end Casper.Blocks
