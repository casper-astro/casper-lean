/- Actual child and primitive streams of multiple-input bus_mux. -/
import CasperLean.Blocks.BusMuxMultiRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busMuxMultiRunAt (outs : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  outs[q]?.getD (Array.replicate (T+1) none)

def busMuxMultiRunInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busMuxMultiRunSelector (n : ℕ) (ws : List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  runBlockStreams ins T (busMuxMultiRunSelectorPrim n ws.length) [busMuxMultiRunInput ins T 0]

def busMuxMultiRunSplit (ws : List ℕ) (ins : Array (Array (Option TV))) (T k : ℕ) :
    Array (Array (Option TV)) :=
  runBlockStreams ins T (busMuxMultiRunSplitPrim ws) [busMuxMultiRunInput ins T (k+1)]

def busMuxMultiRunMuxInputs (n : ℕ) (ws : List ℕ) (ins : Array (Array (Option TV))) (T q : ℕ) :
    List (Array (Option TV)) :=
  busMuxMultiRunAt (busMuxMultiRunSelector n ws ins T) T q ::
    (List.range n).map (fun k => busMuxMultiRunAt (busMuxMultiRunSplit ws ins T k) T q)

def busMuxMultiRunMux (n : ℕ) (ws : List ℕ) (L : ℕ)
    (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.mux n L) (busMuxMultiRunMuxInputs n ws ins T q)

def busMuxMultiRunPack (n : ℕ) (ws : List ℕ) (L : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (bussifyPrim ws.length)
    ((List.range ws.length).map fun q => busMuxMultiRunAt (busMuxMultiRunMux n ws L ins T q) T 0)

def busMuxMultiRunMisc (n L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  runBlockStreams ins T (.delay L true) [busMuxMultiRunInput ins T (n+1)]

/-- Physical outputs retain every current-input gate and type check in the actual children. -/
def busMuxMultiRunStreams (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if m then #[busMuxMultiRunAt (busMuxMultiRunPack n ws L ins T) T 0,
    busMuxMultiRunAt (busMuxMultiRunMisc n L ins T) T 0]
  else #[busMuxMultiRunAt (busMuxMultiRunPack n ws L ins T) T 0]

end Casper.Blocks
