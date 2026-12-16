/- Optional streams of the resolved shared-cosine circuit. The address, flag,
   constant, inversion and output nodes are the original primitives. -/
import CasperLean.Blocks.CosinRunSharedResolvedStructure
import CasperLean.Blocks.CosinRunSharedStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (dist : Bool) (words : Array ℕ)
  (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunSharedResolvedRam : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedResolvedPrims p dist words .lookup)
    ([cosinRunAt (cosinRunSharedAddress p dist ins T false) T 1,
      cosinRunAt (cosinRunSharedZeroData p dist ins T) T 0,
      cosinRunAt (cosinRunSharedZeroWrite p dist ins T) T 0,
      cosinRunAt (cosinRunSharedAddress p dist ins T true) T 1] ++
      if dist then [] else [cosinRunAt (cosinRunSharedZeroData p dist ins T) T 0,
        cosinRunAt (cosinRunSharedZeroWrite p dist ins T) T 0])

def cosinRunSharedResolvedInvertStage (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunSharedPrims p dist (if q then .invert1 else .invert0))
    [cosinRunAt (cosinRunSharedFlagBram p dist ins T q) T 0,
     cosinRunAt (cosinRunSharedResolvedRam p dist words ins T) T (if q then 1 else 0),
     cosinRunAt (if q then cosinRunSharedMiscBram p dist ins T else
       cosinRunSharedConstant p dist ins T) T 0]

def cosinRunSharedResolvedStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunSharedResolvedInvertStage p dist words ins T false) T 0,
    cosinRunAt (cosinRunSharedResolvedInvertStage p dist words ins T true) T 0] ++
      if p.misc then #[cosinRunAt
        (cosinRunSharedResolvedInvertStage p dist words ins T true) T 1] else #[]

def cosinRunSharedResolvedValue : CS → Array (Array (Option TV))
  | .lookup => cosinRunSharedResolvedRam p dist words ins T
  | .invert0 => cosinRunSharedResolvedInvertStage p dist words ins T false
  | .invert1 => cosinRunSharedResolvedInvertStage p dist words ins T true
  | .terminator1 => #[cosinRunAt
      (cosinRunSharedResolvedInvertStage p dist words ins T false) T 1]
  | .out0 => #[cosinRunAt
      (cosinRunSharedResolvedInvertStage p dist words ins T false) T 0]
  | .out1 => #[cosinRunAt
      (cosinRunSharedResolvedInvertStage p dist words ins T true) T 0]
  | .misco => #[cosinRunAt
      (cosinRunSharedResolvedInvertStage p dist words ins T true) T 1]
  | key => cosinRunSharedValue p dist ins T key

theorem cosinRunSharedResolvedValue_equation (key : CS)
    (hk : key ∈ cosinRunSharedNodes dist) :
    cosinRunSharedResolvedValue p dist words ins T key =
      runBlockStreams ins T (cosinRunSharedResolvedPrims p dist words key)
        ((cosinRunSharedDeps dist key).map fun v =>
          cosinRunAt (cosinRunSharedResolvedValue p dist words ins T v.1) T (v.2-1)) := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes] at hk
  all_goals first
    | rfl
    | cases hm : p.misc <;>
        simp [cosinRunSharedResolvedValue,cosinRunSharedResolvedPrims,
          cosinRunSharedValue,cosinRunSharedPrims,cosinRunSharedDeps,hm,runBlockStreams]

end Casper.Blocks
