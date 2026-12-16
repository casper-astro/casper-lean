/- Exact optional streams of the half-cycle address/negation translator. -/
import CasperLean.Blocks.CosinRunHalfStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunHalfPad : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .pad) []

def cosinRunHalfFluff : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .fluff) [cosinRunAt (cosinRunHalfPad p q ins T) T 0, cosinRunInput ins T 0]

def cosinRunHalfQuadrant : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .quadrant) [cosinRunAt (cosinRunHalfFluff p q ins T) T 0]

def cosinRunHalfOffset : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .dirOff) []

def cosinRunHalfShift : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .addSub5) [cosinRunAt (cosinRunHalfOffset p q ins T) T 0, cosinRunAt (cosinRunHalfQuadrant p q ins T) T 0]

def cosinRunHalfLookup : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .lookup) [cosinRunAt (cosinRunHalfFluff p q ins T) T 0]

def cosinRunHalfConcat : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .concat) [cosinRunAt (cosinRunHalfShift p q ins T) T 0, cosinRunAt (cosinRunHalfLookup p q ins T) T 0]

def cosinRunHalfSlice : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .newAdd) [cosinRunAt (cosinRunHalfConcat p q ins T) T 0]

def cosinRunHalfAddDelay : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .delay14) [cosinRunAt (cosinRunHalfSlice p q ins T) T 0]

def cosinRunHalfMuxDelay : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .delay13) [cosinRunAt (cosinRunHalfAddDelay p q ins T) T 0]

def cosinRunHalfConvert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .convert2) [cosinRunAt (cosinRunHalfMuxDelay p q ins T) T 0]

def cosinRunHalfInvert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .invert) [cosinRunAt (cosinRunHalfShift p q ins T) T 0]

def cosinRunHalfFlag : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .delay2) [cosinRunAt (cosinRunHalfInvert p q ins T) T 0]

def cosinRunHalfMisc : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunHalfPrims p q .delay1) [cosinRunInput ins T 1]

/-- Physical output ports: negate, address, miscellaneous input. -/
def cosinRunHalfStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunHalfFlag p q ins T) T 0,
    cosinRunAt (cosinRunHalfConvert p q ins T) T 0,
    cosinRunAt (cosinRunHalfMisc p q ins T) T 0]

def cosinRunHalfValue : AC → Array (Array (Option TV))
  | .theta => #[cosinRunInput ins T 0] | .misci => #[cosinRunInput ins T 1]
  | .pad => cosinRunHalfPad p q ins T
  | .fluff => cosinRunHalfFluff p q ins T
  | .quadrant => cosinRunHalfQuadrant p q ins T
  | .dirOff => cosinRunHalfOffset p q ins T
  | .addSub5 => cosinRunHalfShift p q ins T
  | .lookup => cosinRunHalfLookup p q ins T
  | .concat => cosinRunHalfConcat p q ins T
  | .newAdd => cosinRunHalfSlice p q ins T
  | .delay14 => cosinRunHalfAddDelay p q ins T
  | .delay13 => cosinRunHalfMuxDelay p q ins T
  | .convert2 => cosinRunHalfConvert p q ins T
  | .invert => cosinRunHalfInvert p q ins T
  | .delay2 => cosinRunHalfFlag p q ins T
  | .delay1 => cosinRunHalfMisc p q ins T
  | .add => #[cosinRunAt (cosinRunHalfConvert p q ins T) T 0]
  | .negate => #[cosinRunAt (cosinRunHalfFlag p q ins T) T 0]
  | .misco => #[cosinRunAt (cosinRunHalfMisc p q ins T) T 0] | _ => #[]

theorem cosinRunHalfValue_equation (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    cosinRunHalfValue p q ins T key = runBlockStreams ins T (cosinRunHalfPrims p q key)
      ((cosinRunHalfDeps key).map fun v => cosinRunAt (cosinRunHalfValue p q ins T v.1) T (v.2-1)) := by
  cases key <;> simp [cosinRunHalfNodes] at hk
  all_goals rfl

end Casper.Blocks
