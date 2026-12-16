/- Explicit optional streams of the actual zero-initialized bus_single_port_ram graph. -/
import CasperLean.Blocks.BusSinglePortRamZero
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev BszStream := Array (Option TV)
abbrev BszOutputs := Array BszStream

def busSpramZeroNone (T : ℕ) : BszStream := Array.replicate (T+1) none

/-- One-based source input, clipped to the runner's finite time window. -/
def busSpramZeroInput (ins : Array BszStream) (T port : ℕ) : BszStream :=
  (List.range (T+1)).toArray.map fun t => (ins[port-1]?.bind (·[t]?)).getD none

/-- One-based output accessor, retaining the runner's missing-port fallback. -/
def busSpramZeroPort (T : ℕ) (outs : BszOutputs) (port : ℕ) : BszStream :=
  outs[port-1]?.getD (busSpramZeroNone T)

/-- Every child below is evaluated with its exact primitive from the source drawing. -/
def busSpramZeroRun (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) (key : BSR)
    (srcs : List BszStream) : BszOutputs :=
  runBlockStreams ins T (busSpramZeroPrim p word key) srcs

def busSpramZeroRepAddr (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .repAddr [busSpramZeroInput ins T 1]

def busSpramZeroDdin (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .ddin [busSpramZeroInput ins T 2]

def busSpramZeroRepWe (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .repWe [busSpramZeroInput ins T 3]

def busSpramZeroRepEn (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .repEn [busSpramZeroInput ins T 4]

def busSpramZeroDebusAddr (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .debusAddr
    [busSpramZeroPort T (busSpramZeroRepAddr p word ins T) 1]

def busSpramZeroDebusDin (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .debusDin
    [busSpramZeroPort T (busSpramZeroDdin p word ins T) 1]

def busSpramZeroDebusWe (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .debusWe
    [busSpramZeroPort T (busSpramZeroRepWe p word ins T) 1]

def busSpramZeroDebusEn (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .debusEn
    [busSpramZeroPort T (busSpramZeroRepEn p word ins T) 1]

def busSpramZeroDmisc0 (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .dmisc0
    [busSpramZeroInput ins T (if p.async then 5 else 4)]

/-- Each bank receives the modulo-selected replicated controls and its own data field. -/
def busSpramZeroBramInputs (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i : ℕ) : List BszStream :=
  let c := busSpramZeroControlPort p word i
  [busSpramZeroPort T (busSpramZeroDebusAddr p word ins T) c,
   busSpramZeroPort T (busSpramZeroDebusDin p word ins T) (i+1),
   busSpramZeroPort T (busSpramZeroDebusWe p word ins T) c] ++
  if p.async then [busSpramZeroPort T (busSpramZeroDebusEn p word ins T) c] else []

def busSpramZeroBram (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T (.bram i) (busSpramZeroBramInputs p word ins T i)

def busSpramZeroDen (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .den
    [busSpramZeroPort T (busSpramZeroDebusEn p word ins T)
      (busSpramZeroReplications p word)]

def busSpramZeroDmisc1 (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .dmisc1
    [busSpramZeroPort T (busSpramZeroDmisc0 p word ins T) 1]

def busSpramZeroBussify (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .bussify
    ((List.range (busSpramZeroCount p word)).map fun i =>
      busSpramZeroPort T (busSpramZeroBram p word ins T i) 1)

/-- Per-source-block stream table. Conditional keys are defined even when absent
from a particular layout; the compiled table uses only drawn keys. -/
def busSpramZeroStreams (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BSR → BszOutputs
  | .addr => #[busSpramZeroInput ins T 1]
  | .din => #[busSpramZeroInput ins T 2]
  | .we => #[busSpramZeroInput ins T 3]
  | .en => #[busSpramZeroInput ins T 4]
  | .misci => #[busSpramZeroInput ins T (if p.async then 5 else 4)]
  | .repAddr => busSpramZeroRepAddr p word ins T
  | .ddin => busSpramZeroDdin p word ins T
  | .repWe => busSpramZeroRepWe p word ins T
  | .repEn => busSpramZeroRepEn p word ins T
  | .debusAddr => busSpramZeroDebusAddr p word ins T
  | .debusDin => busSpramZeroDebusDin p word ins T
  | .debusWe => busSpramZeroDebusWe p word ins T
  | .debusEn => busSpramZeroDebusEn p word ins T
  | .dmisc0 => busSpramZeroDmisc0 p word ins T
  | .bram i => busSpramZeroBram p word ins T i
  | .den => busSpramZeroDen p word ins T
  | .dmisc1 => busSpramZeroDmisc1 p word ins T
  | .bussify => busSpramZeroBussify p word ins T
  | .dout => #[busSpramZeroPort T (busSpramZeroBussify p word ins T) 1]
  | .dvalid => #[busSpramZeroPort T (busSpramZeroDen p word ins T) 1]
  | .misco => #[busSpramZeroPort T (busSpramZeroDmisc1 p word ins T) 1]

/-- The exact indexed candidate table for the real scheduler proof. -/
def busSpramZeroTable (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : Array BszOutputs :=
  (busSpramZeroRaw p word).blocks.toArray.map fun block =>
    busSpramZeroStreams p word ins T block.1

/-- Physical output order of the source, including optional valid and misc ports. -/
def busSpramZeroOutputs (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  #[busSpramZeroPort T (busSpramZeroBussify p word ins T) 1] ++
  (if p.async then #[busSpramZeroPort T (busSpramZeroDen p word ins T) 1] else #[]) ++
  (if p.misc then #[busSpramZeroPort T (busSpramZeroDmisc1 p word ins T) 1] else #[])

end Casper.Blocks
