/- Exact optional streams through the packed full-cycle cosin parent. -/
import CasperLean.Blocks.CosinRunPackedStructure
import CasperLean.Blocks.CosinRunDirectStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunPackedAssert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p .assert) [cosinRunInput ins T 0]
def cosinRunPackedMisc : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p .misci) []
def cosinRunPackedConstant : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p .const4) []
def cosinRunPackedAddress (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p (if q then .addConvert1 else .addConvert0))
    [cosinRunAt (cosinRunPackedAssert p ins T) T 0,
     cosinRunAt (if q then cosinRunPackedMisc p ins T else cosinRunPackedConstant p ins T) T 0]
def cosinRunPackedMiscBram : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p .delay)
    [cosinRunAt (cosinRunPackedAddress p ins T true) T 2]
def cosinRunPackedRom : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p .rom)
    [cosinRunAt (cosinRunPackedAddress p ins T false) T 1]
def cosinRunPackedSplit : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p .cToRi)
    [cosinRunAt (cosinRunPackedRom p ins T) T 0]
def cosinRunPackedFlagBram (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p (if q then .delay8 else .delay10))
    [cosinRunAt (cosinRunPackedAddress p ins T q) T 0]
def cosinRunPackedInvertStage (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedPrims p (if q then .invert1 else .invert0))
    [cosinRunAt (cosinRunPackedFlagBram p ins T q) T 0,
     cosinRunAt (cosinRunPackedSplit p ins T) T (if q then 1 else 0),
     cosinRunAt (if q then cosinRunPackedMiscBram p ins T else cosinRunPackedConstant p ins T) T 0]

/-- Physical outputs are cosine, negative sine, and optional miscellaneous data. -/
def cosinRunPackedStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunPackedInvertStage p ins T false) T 0,
    cosinRunAt (cosinRunPackedInvertStage p ins T true) T 0] ++
      if p.misc then #[cosinRunAt (cosinRunPackedInvertStage p ins T true) T 1] else #[]

def cosinRunPackedValue : CS → Array (Array (Option TV))
  | .theta => #[cosinRunInput ins T 0] | .assert => cosinRunPackedAssert p ins T
  | .misci => cosinRunPackedMisc p ins T | .const4 | .const5 => cosinRunPackedConstant p ins T
  | .addConvert0 => cosinRunPackedAddress p ins T false | .addConvert1 => cosinRunPackedAddress p ins T true
  | .delay => cosinRunPackedMiscBram p ins T | .rom => cosinRunPackedRom p ins T
  | .cToRi => cosinRunPackedSplit p ins T
  | .delay8 => cosinRunPackedFlagBram p ins T true | .delay10 => cosinRunPackedFlagBram p ins T false
  | .invert0 => cosinRunPackedInvertStage p ins T false | .invert1 => cosinRunPackedInvertStage p ins T true
  | .terminator => #[cosinRunAt (cosinRunPackedAddress p ins T false) T 2]
  | .terminator4 => #[cosinRunAt (cosinRunPackedAddress p ins T true) T 1]
  | .terminator1 => #[cosinRunAt (cosinRunPackedInvertStage p ins T false) T 1]
  | .out0 => #[cosinRunAt (cosinRunPackedInvertStage p ins T false) T 0]
  | .out1 => #[cosinRunAt (cosinRunPackedInvertStage p ins T true) T 0]
  | .misco => #[cosinRunAt (cosinRunPackedInvertStage p ins T true) T 1] | _ => #[]

theorem cosinRunPackedValue_equation (key : CS) (hk : key ∈ cosinRunPackedNodes) :
    cosinRunPackedValue p ins T key = runBlockStreams ins T (cosinRunPackedPrims p key)
      ((cosinRunPackedDeps key).map fun v => cosinRunAt (cosinRunPackedValue p ins T v.1) T (v.2-1)) := by
  cases key <;> simp [cosinRunPackedNodes] at hk
  all_goals first | rfl | cases hm : p.misc <;> simp [cosinRunPackedValue,cosinRunPackedPrims,cosinRunPackedDeps,hm,runBlockStreams]

end Casper.Blocks
