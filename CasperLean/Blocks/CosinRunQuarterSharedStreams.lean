/- Exact optional streams through the source shared quarter-cycle parent. -/
import CasperLean.Blocks.CosinRunQuarterSharedStructure
import CasperLean.Blocks.CosinRunDirectStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (dist : Bool) (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunQuarterSharedAssert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist .assert) [cosinRunInput ins T 0]
def cosinRunQuarterSharedMisc : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist .misci) []
def cosinRunQuarterSharedConstant : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist .const4) []
def cosinRunQuarterSharedAddress (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist (if q then .addConvert1 else .addConvert0))
    [cosinRunAt (cosinRunQuarterSharedAssert p dist ins T) T 0,
     cosinRunAt (if q then cosinRunQuarterSharedMisc p dist ins T else cosinRunQuarterSharedConstant p dist ins T) T 0]
def cosinRunQuarterSharedMiscBram : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist .delay)
    [cosinRunAt (cosinRunQuarterSharedAddress p dist ins T true) T 2]
def cosinRunQuarterSharedZeroData : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist .const) []
def cosinRunQuarterSharedZeroWrite : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist .const2) []
def cosinRunQuarterSharedRam : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist .lookup)
    ([cosinRunAt (cosinRunQuarterSharedAddress p dist ins T false) T 1,
      cosinRunAt (cosinRunQuarterSharedZeroData p dist ins T) T 0,
      cosinRunAt (cosinRunQuarterSharedZeroWrite p dist ins T) T 0,
      cosinRunAt (cosinRunQuarterSharedAddress p dist ins T true) T 1] ++
      if dist then [] else [cosinRunAt (cosinRunQuarterSharedZeroData p dist ins T) T 0,
        cosinRunAt (cosinRunQuarterSharedZeroWrite p dist ins T) T 0])
def cosinRunQuarterSharedFlagBram (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist (if q then .delay8 else .delay10))
    [cosinRunAt (cosinRunQuarterSharedAddress p dist ins T q) T 0]
def cosinRunQuarterSharedInvertStage (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunQuarterSharedPrims p dist (if q then .invert1 else .invert0))
    [cosinRunAt (cosinRunQuarterSharedFlagBram p dist ins T q) T 0,
     cosinRunAt (cosinRunQuarterSharedRam p dist ins T) T (if q then 1 else 0),
     cosinRunAt (if q then cosinRunQuarterSharedMiscBram p dist ins T else cosinRunQuarterSharedConstant p dist ins T) T 0]

/-- Physical outputs are cosine, negative sine, and optional miscellaneous data. -/
def cosinRunQuarterSharedStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunQuarterSharedInvertStage p dist ins T false) T 0,
    cosinRunAt (cosinRunQuarterSharedInvertStage p dist ins T true) T 0] ++
      if p.misc then #[cosinRunAt (cosinRunQuarterSharedInvertStage p dist ins T true) T 1] else #[]

def cosinRunQuarterSharedValue : CS → Array (Array (Option TV))
  | .theta => #[cosinRunInput ins T 0] | .assert => cosinRunQuarterSharedAssert p dist ins T
  | .misci => cosinRunQuarterSharedMisc p dist ins T | .const4 | .const5 => cosinRunQuarterSharedConstant p dist ins T
  | .addConvert0 => cosinRunQuarterSharedAddress p dist ins T false | .addConvert1 => cosinRunQuarterSharedAddress p dist ins T true
  | .delay => cosinRunQuarterSharedMiscBram p dist ins T | .lookup => cosinRunQuarterSharedRam p dist ins T
  | .const | .const1 => cosinRunQuarterSharedZeroData p dist ins T
  | .const2 | .const3 => cosinRunQuarterSharedZeroWrite p dist ins T
  | .delay8 => cosinRunQuarterSharedFlagBram p dist ins T true | .delay10 => cosinRunQuarterSharedFlagBram p dist ins T false
  | .invert0 => cosinRunQuarterSharedInvertStage p dist ins T false | .invert1 => cosinRunQuarterSharedInvertStage p dist ins T true
  | .terminator => #[cosinRunAt (cosinRunQuarterSharedAddress p dist ins T false) T 2]
  | .terminator1 => #[cosinRunAt (cosinRunQuarterSharedInvertStage p dist ins T false) T 1]
  | .out0 => #[cosinRunAt (cosinRunQuarterSharedInvertStage p dist ins T false) T 0]
  | .out1 => #[cosinRunAt (cosinRunQuarterSharedInvertStage p dist ins T true) T 0]
  | .misco => #[cosinRunAt (cosinRunQuarterSharedInvertStage p dist ins T true) T 1] | _ => #[]

theorem cosinRunQuarterSharedValue_equation (key : CS) (hk : key ∈ cosinRunQuarterSharedNodes dist) :
    cosinRunQuarterSharedValue p dist ins T key = runBlockStreams ins T (cosinRunQuarterSharedPrims p dist key)
      ((cosinRunQuarterSharedDeps dist key).map fun v => cosinRunAt (cosinRunQuarterSharedValue p dist ins T v.1) T (v.2-1)) := by
  cases dist <;> cases key <;> simp [cosinRunQuarterSharedNodes] at hk
  all_goals first | rfl | cases hm : p.misc <;> simp [cosinRunQuarterSharedValue,cosinRunQuarterSharedPrims,cosinRunQuarterSharedDeps,hm,runBlockStreams]

end Casper.Blocks
