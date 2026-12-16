/- Exact optional-stream address translation for full-cycle packed cosin. -/
import CasperLean.Blocks.CosinRunDirectStructure
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cosinRunAt (outs : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  outs[q]?.getD (Array.replicate (T+1) none)

def cosinRunInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

variable (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ)

def cosinRunDirectSlice : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunDirectPrims p .newAdd) [cosinRunInput ins T 0]

def cosinRunDirectAddDelay : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunDirectPrims p .delay14) [cosinRunAt (cosinRunDirectSlice p ins T) T 0]

def cosinRunDirectMuxDelay : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunDirectPrims p .delay13) [cosinRunAt (cosinRunDirectAddDelay p ins T) T 0]

def cosinRunDirectConvert : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunDirectPrims p .convert2) [cosinRunAt (cosinRunDirectMuxDelay p ins T) T 0]

def cosinRunDirectConst : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunDirectPrims p .invert) []

def cosinRunDirectMisc : Array (Array (Option TV)) :=
  runBlockStreams ins T (cosinRunDirectPrims p .delay1) [cosinRunInput ins T 1]

/-- Physical ports are negate flag, address, and miscellaneous data. -/
def cosinRunDirectStreams : Array (Array (Option TV)) :=
  #[cosinRunAt (cosinRunDirectConst p ins T) T 0,
    cosinRunAt (cosinRunDirectConvert p ins T) T 0,
    cosinRunAt (cosinRunDirectMisc p ins T) T 0]

def cosinRunDirectValue : AC → Array (Array (Option TV))
  | .theta => #[cosinRunInput ins T 0] | .misci => #[cosinRunInput ins T 1]
  | .newAdd => cosinRunDirectSlice p ins T | .delay14 => cosinRunDirectAddDelay p ins T
  | .delay13 => cosinRunDirectMuxDelay p ins T | .convert2 => cosinRunDirectConvert p ins T
  | .invert => cosinRunDirectConst p ins T | .delay1 => cosinRunDirectMisc p ins T
  | .add => #[cosinRunAt (cosinRunDirectConvert p ins T) T 0]
  | .negate => #[cosinRunAt (cosinRunDirectConst p ins T) T 0]
  | .misco => #[cosinRunAt (cosinRunDirectMisc p ins T) T 0] | _ => #[]

theorem cosinRunDirectValue_equation (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    cosinRunDirectValue p ins T key = runBlockStreams ins T (cosinRunDirectPrims p key)
      ((cosinRunDirectDeps key).map fun v => cosinRunAt (cosinRunDirectValue p ins T v.1) T (v.2-1)) := by
  cases key <;> simp [cosinRunDirectNodes] at hk
  all_goals rfl

end Casper.Blocks
