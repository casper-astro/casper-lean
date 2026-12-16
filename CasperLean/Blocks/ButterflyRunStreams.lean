/- Exact optional streams through all source butterfly branches. -/
import CasperLean.Blocks.ButterflyRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def butterflyRunAt (outs : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  outs[q]?.getD (Array.replicate (T+1) none)

def butterflyRunInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

variable (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (ins : Array (Array (Option TV))) (T : ℕ)

def butterflyRunTwiddle : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .twiddle)
    [butterflyRunInput ins T 0,butterflyRunInput ins T 1,butterflyRunInput ins T 2]

def butterflyRunAdd (sub : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem (if sub then .busSub else .busAdd))
    [butterflyRunAt (butterflyRunTwiddle p quant ofl twSem ins T) T 0,
     butterflyRunAt (butterflyRunTwiddle p quant ofl twSem ins T) T 1]

def butterflyRunConcat : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .concat)
    [butterflyRunAt (butterflyRunAdd p quant ofl twSem ins T false) T 0,
     butterflyRunAt (butterflyRunAdd p quant ofl twSem ins T true) T 0]

def butterflyRunShift : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .shiftReplicate) [butterflyRunInput ins T 3]

def butterflyRunScale : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .busScale)
    [butterflyRunAt (butterflyRunConcat p quant ofl twSem ins T) T 0]

def butterflyRunNorm (down : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem (if down then .busNorm1 else .busNorm0))
    [butterflyRunAt (if down then butterflyRunScale p quant ofl twSem ins T
      else butterflyRunConcat p quant ofl twSem ins T) T 0]

def butterflyRunMux : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .mux)
    [butterflyRunAt (butterflyRunShift p quant ofl twSem ins T) T 0,
     butterflyRunAt (butterflyRunNorm p quant ofl twSem ins T false) T 0,
     butterflyRunAt (butterflyRunNorm p quant ofl twSem ins T true) T 0]

def butterflyRunConvert : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .busConvert)
    [butterflyRunAt (if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then butterflyRunMux p quant ofl twSem ins T
      else if ¬p.bitgrowth ∧ p.downshift then butterflyRunScale p quant ofl twSem ins T
      else butterflyRunConcat p quant ofl twSem ins T) T 0]

def butterflyRunExpand : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .busExpand)
    [butterflyRunAt (butterflyRunConvert p quant ofl twSem ins T) T 0]

def butterflyRunMunge : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .munge)
    [butterflyRunAt (butterflyRunConvert p quant ofl twSem ins T) T 1]

def butterflyRunConstant : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .constant) []

def butterflyRunFlags : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .busRelational)
    [butterflyRunAt (butterflyRunConstant p quant ofl twSem ins T) T 0,
     butterflyRunAt (butterflyRunMunge p quant ofl twSem ins T) T 0]

def butterflyRunSync : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .delay0)
    [butterflyRunAt (butterflyRunTwiddle p quant ofl twSem ins T) T 2]

def butterflyRunTerminator : Array (Array (Option TV)) :=
  runBlockStreams ins T (butterflyRunPrims p quant ofl twSem .terminator) [butterflyRunInput ins T 3]

/-- Physical order is a+bw, a-bw, overflow flag bus, sync. -/
def butterflyRunStreams : Array (Array (Option TV)) :=
  #[butterflyRunAt (butterflyRunExpand p quant ofl twSem ins T) T 0,
    butterflyRunAt (butterflyRunExpand p quant ofl twSem ins T) T 1,
    butterflyRunAt (butterflyRunFlags p quant ofl twSem ins T) T 0,
    butterflyRunAt (butterflyRunSync p quant ofl twSem ins T) T 0]

def butterflyRunValue : BF → Array (Array (Option TV))
  | .a => #[butterflyRunInput ins T 0] | .b => #[butterflyRunInput ins T 1]
  | .syncIn => #[butterflyRunInput ins T 2] | .shift => #[butterflyRunInput ins T 3]
  | .apbw => #[butterflyRunAt (butterflyRunExpand p quant ofl twSem ins T) T 0]
  | .ambw => #[butterflyRunAt (butterflyRunExpand p quant ofl twSem ins T) T 1]
  | .of => #[butterflyRunAt (butterflyRunFlags p quant ofl twSem ins T) T 0]
  | .syncOut => #[butterflyRunAt (butterflyRunSync p quant ofl twSem ins T) T 0]
  | .twiddle => butterflyRunTwiddle p quant ofl twSem ins T
  | .busAdd => butterflyRunAdd p quant ofl twSem ins T false
  | .busSub => butterflyRunAdd p quant ofl twSem ins T true
  | .concat => butterflyRunConcat p quant ofl twSem ins T
  | .busConvert => butterflyRunConvert p quant ofl twSem ins T
  | .shiftReplicate => butterflyRunShift p quant ofl twSem ins T
  | .busNorm0 => butterflyRunNorm p quant ofl twSem ins T false
  | .busScale => butterflyRunScale p quant ofl twSem ins T
  | .busNorm1 => butterflyRunNorm p quant ofl twSem ins T true
  | .mux => butterflyRunMux p quant ofl twSem ins T
  | .terminator => butterflyRunTerminator p quant ofl twSem ins T
  | .busExpand => butterflyRunExpand p quant ofl twSem ins T
  | .munge => butterflyRunMunge p quant ofl twSem ins T
  | .constant => butterflyRunConstant p quant ofl twSem ins T
  | .busRelational => butterflyRunFlags p quant ofl twSem ins T
  | .delay0 => butterflyRunSync p quant ofl twSem ins T

theorem butterflyRunValue_equation (key : BF) :
    butterflyRunValue p quant ofl twSem ins T key =
      runBlockStreams ins T (butterflyRunPrims p quant ofl twSem key)
        ((butterflyRunDeps p key).map fun v =>
          butterflyRunAt (butterflyRunValue p quant ofl twSem ins T v.1) T (v.2-1)) := by
  cases key
  all_goals first
    | rfl
    | simp only [butterflyRunValue,butterflyRunDeps,butterflyRunConvert]
      split_ifs <;> rfl

end Casper.Blocks
