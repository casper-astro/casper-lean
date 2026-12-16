/- Exact optional streams through the source shared half-cycle parent. -/
import CasperLean.Blocks.CosinRunSharedStructure
import CasperLean.Blocks.CosinRunDirectStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (dist : Bool) (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunSharedAssert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist .assert) [cosinRunInput ins T 0]
def cosinRunSharedMisc : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist .misci) []
def cosinRunSharedConstant : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist .const4) []
def cosinRunSharedAddress (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist (if q then .addConvert1 else .addConvert0))
    [cosinRunAt (cosinRunSharedAssert p dist ins T) T 0,
     cosinRunAt (if q then cosinRunSharedMisc p dist ins T else cosinRunSharedConstant p dist ins T) T 0]
def cosinRunSharedMiscBram : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist .delay)
    [cosinRunAt (cosinRunSharedAddress p dist ins T true) T 2]
def cosinRunSharedZeroData : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist .const) []
def cosinRunSharedZeroWrite : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist .const2) []
def cosinRunSharedRam : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist .lookup)
    ([cosinRunAt (cosinRunSharedAddress p dist ins T false) T 1,
      cosinRunAt (cosinRunSharedZeroData p dist ins T) T 0,
      cosinRunAt (cosinRunSharedZeroWrite p dist ins T) T 0,
      cosinRunAt (cosinRunSharedAddress p dist ins T true) T 1] ++
      if dist then [] else [cosinRunAt (cosinRunSharedZeroData p dist ins T) T 0,
        cosinRunAt (cosinRunSharedZeroWrite p dist ins T) T 0])
def cosinRunSharedFlagBram (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist (if q then .delay8 else .delay10))
    [cosinRunAt (cosinRunSharedAddress p dist ins T q) T 0]
def cosinRunSharedInvertStage (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist (if q then .invert1 else .invert0))
    [cosinRunAt (cosinRunSharedFlagBram p dist ins T q) T 0,
     cosinRunAt (cosinRunSharedRam p dist ins T) T (if q then 1 else 0),
     cosinRunAt (if q then cosinRunSharedMiscBram p dist ins T else cosinRunSharedConstant p dist ins T) T 0]

/-- Physical outputs are cosine, negative sine, and optional miscellaneous data. -/
def cosinRunSharedStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunSharedInvertStage p dist ins T false) T 0,
    cosinRunAt (cosinRunSharedInvertStage p dist ins T true) T 0] ++
      if p.misc then #[cosinRunAt (cosinRunSharedInvertStage p dist ins T true) T 1] else #[]

def cosinRunSharedValue : CS → Array (Array (Option TV))
  | .theta => #[cosinRunInput ins T 0] | .assert => cosinRunSharedAssert p dist ins T
  | .misci => cosinRunSharedMisc p dist ins T | .const4 | .const5 => cosinRunSharedConstant p dist ins T
  | .addConvert0 => cosinRunSharedAddress p dist ins T false | .addConvert1 => cosinRunSharedAddress p dist ins T true
  | .delay => cosinRunSharedMiscBram p dist ins T | .lookup => cosinRunSharedRam p dist ins T
  | .const | .const1 => cosinRunSharedZeroData p dist ins T
  | .const2 | .const3 => cosinRunSharedZeroWrite p dist ins T
  | .delay8 => cosinRunSharedFlagBram p dist ins T true | .delay10 => cosinRunSharedFlagBram p dist ins T false
  | .invert0 => cosinRunSharedInvertStage p dist ins T false | .invert1 => cosinRunSharedInvertStage p dist ins T true
  | .terminator => #[cosinRunAt (cosinRunSharedAddress p dist ins T false) T 2]
  | .terminator1 => #[cosinRunAt (cosinRunSharedInvertStage p dist ins T false) T 1]
  | .out0 => #[cosinRunAt (cosinRunSharedInvertStage p dist ins T false) T 0]
  | .out1 => #[cosinRunAt (cosinRunSharedInvertStage p dist ins T true) T 0]
  | .misco => #[cosinRunAt (cosinRunSharedInvertStage p dist ins T true) T 1] | _ => #[]

theorem cosinRunSharedValue_equation (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    cosinRunSharedValue p dist ins T key = runBlockStreams ins T (cosinRunSharedPrims p dist key)
      ((cosinRunSharedDeps dist key).map fun v => cosinRunAt (cosinRunSharedValue p dist ins T v.1) T (v.2-1)) := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes] at hk
  all_goals first | rfl | cases hm : p.misc <;> simp [cosinRunSharedValue,cosinRunSharedPrims,cosinRunSharedDeps,hm,runBlockStreams]

end Casper.Blocks
