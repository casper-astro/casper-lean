/- Exact optional streams through the packed half-cycle cosin parent. -/
import CasperLean.Blocks.CosinRunPackedHalfStructure
import CasperLean.Blocks.CosinRunDirectStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunPackedHalfAssert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p .assert) [cosinRunInput ins T 0]
def cosinRunPackedHalfMisc : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p .misci) []
def cosinRunPackedHalfConstant : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p .const4) []
def cosinRunPackedHalfAddress (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p (if q then .addConvert1 else .addConvert0))
    [cosinRunAt (cosinRunPackedHalfAssert p ins T) T 0,
     cosinRunAt (if q then cosinRunPackedHalfMisc p ins T else cosinRunPackedHalfConstant p ins T) T 0]
def cosinRunPackedHalfMiscBram : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p .delay)
    [cosinRunAt (cosinRunPackedHalfAddress p ins T true) T 2]
def cosinRunPackedHalfRom : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p .rom)
    [cosinRunAt (cosinRunPackedHalfAddress p ins T false) T 1]
def cosinRunPackedHalfSplit : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p .cToRi)
    [cosinRunAt (cosinRunPackedHalfRom p ins T) T 0]
def cosinRunPackedHalfFlagBram (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p (if q then .delay8 else .delay10))
    [cosinRunAt (cosinRunPackedHalfAddress p ins T q) T 0]
def cosinRunPackedHalfInvertStage (q : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunPackedHalfPrims p (if q then .invert1 else .invert0))
    [cosinRunAt (cosinRunPackedHalfFlagBram p ins T q) T 0,
     cosinRunAt (cosinRunPackedHalfSplit p ins T) T (if q then 1 else 0),
     cosinRunAt (if q then cosinRunPackedHalfMiscBram p ins T else cosinRunPackedHalfConstant p ins T) T 0]

/-- Physical outputs are cosine, negative sine, and optional miscellaneous data. -/
def cosinRunPackedHalfStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunPackedHalfInvertStage p ins T false) T 0,
    cosinRunAt (cosinRunPackedHalfInvertStage p ins T true) T 0] ++
      if p.misc then #[cosinRunAt (cosinRunPackedHalfInvertStage p ins T true) T 1] else #[]

def cosinRunPackedHalfValue : CS → Array (Array (Option TV))
  | .theta => #[cosinRunInput ins T 0] | .assert => cosinRunPackedHalfAssert p ins T
  | .misci => cosinRunPackedHalfMisc p ins T | .const4 | .const5 => cosinRunPackedHalfConstant p ins T
  | .addConvert0 => cosinRunPackedHalfAddress p ins T false | .addConvert1 => cosinRunPackedHalfAddress p ins T true
  | .delay => cosinRunPackedHalfMiscBram p ins T | .rom => cosinRunPackedHalfRom p ins T
  | .cToRi => cosinRunPackedHalfSplit p ins T
  | .delay8 => cosinRunPackedHalfFlagBram p ins T true | .delay10 => cosinRunPackedHalfFlagBram p ins T false
  | .invert0 => cosinRunPackedHalfInvertStage p ins T false | .invert1 => cosinRunPackedHalfInvertStage p ins T true
  | .terminator => #[cosinRunAt (cosinRunPackedHalfAddress p ins T false) T 2]
  | .terminator4 => #[cosinRunAt (cosinRunPackedHalfAddress p ins T true) T 1]
  | .terminator1 => #[cosinRunAt (cosinRunPackedHalfInvertStage p ins T false) T 1]
  | .out0 => #[cosinRunAt (cosinRunPackedHalfInvertStage p ins T false) T 0]
  | .out1 => #[cosinRunAt (cosinRunPackedHalfInvertStage p ins T true) T 0]
  | .misco => #[cosinRunAt (cosinRunPackedHalfInvertStage p ins T true) T 1] | _ => #[]

theorem cosinRunPackedHalfValue_equation (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    cosinRunPackedHalfValue p ins T key = runBlockStreams ins T (cosinRunPackedHalfPrims p key)
      ((cosinRunPackedHalfDeps key).map fun v => cosinRunAt (cosinRunPackedHalfValue p ins T v.1) T (v.2-1)) := by
  cases key <;> simp [cosinRunPackedHalfNodes] at hk
  all_goals first | rfl | cases hm : p.misc <;> simp [cosinRunPackedHalfValue,cosinRunPackedHalfPrims,cosinRunPackedHalfDeps,hm,runBlockStreams]

end Casper.Blocks
