/- Sample-local forms of the actual encoded lane operations.
These are exact finite-width operations, not ideal arithmetic. -/
import CasperLean.FFT.BiplexMachine

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

def biplexConvertNow (ls : List BusConvertLane) (x : ℕ) : TV :=
  busConvertOutput ls 0 (fun _ => x) 0

def biplexAddNow (ls : List BusAddsubLane) (x y : ℕ) : TV :=
  busAddsubOutput ls 0 (fun _ => x) (fun _ => y) 0

def biplexMultNow (ls : List BusMultComplexLane) (x y : ℕ) : TV :=
  busMultComplexOutput ls ⟨0,0,0⟩ (fun _ => x) (fun _ => y) 0

def biplexMuxNow (n : ℕ) (ws : List ℕ) (sel : TV) (xs : ℕ → TV) : TV :=
  busMuxOutput n ws 0 (fun _ => sel) (fun k _ => xs k) 0

/-- Exact requantize/fit/toBits lane operations, in source packed order. -/
theorem biplexConvertNow_bits (ls : List BusConvertLane) (x : ℕ) :
    (biplexConvertNow ls x).bits=Casper.concat ((List.range ls.length).map fun i =>
      (busConvertLaneWord ls i x,(ls.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩).outputWidth)) := by
  simp [biplexConvertNow,busConvertOutput,busConvertLaneValue,BusConvertLane.outputTy,delayed,Function.comp_def]

/-- Exact signedness, binary-point and output-fit operations for each add/sub lane. -/
theorem biplexAddNow_bits (ls : List BusAddsubLane) (x y : ℕ) :
    (biplexAddNow ls x y).bits=Casper.concat ((List.range ls.length).map fun i =>
      (busAddsubLaneWord ls i x y,(busAddsubAt ls i).outputWidth)) := by
  simp [biplexAddNow,busAddsubOutput,busAddsubLaneValue,delayed,Function.comp_def]

/-- Exact four-product complex arithmetic and its source output conversion. -/
theorem biplexMultNow_lane (ls : List BusMultComplexLane) (x y i : ℕ) :
    busMultComplexLaneValue ls ⟨0,0,0⟩ (fun _ => x) (fun _ => y) 0 i=
      cmOutput (busMultComplexAt ls i).cmultCfg
        (busMultComplexAR ls x i) (busMultComplexAI ls x i)
        (busMultComplexBR ls y i) (busMultComplexBI ls y i) := by
  simp [busMultComplexLaneValue,BusMultComplexLatency.total,delayed]

/-- Collapse an actual registered converter after its own fill. -/
theorem biplexConvert_sample (ls : List BusConvertLane) (L t : ℕ) (x : ℕ → ℕ) :
    busConvertOutput ls L x (t+L)=biplexConvertNow ls (x t) := by
  simp [busConvertOutput,busConvertLaneValue,biplexConvertNow,delayed]

/-- Collapse an actual registered add/sub after its own fill. -/
theorem biplexAdd_sample (ls : List BusAddsubLane) (L t : ℕ) (x y : ℕ → ℕ) :
    busAddsubOutput ls L x y (t+L)=biplexAddNow ls (x t) (y t) := by
  simp [busAddsubOutput,busAddsubLaneValue,biplexAddNow,delayed]

/-- The actual complex pipeline consumes all four components at the same sample. -/
theorem biplexMult_sample (ls : List BusMultComplexLane) (L : BusMultComplexLatency)
    (t : ℕ) (x y : ℕ → ℕ) :
    busMultComplexOutput ls L x y (t+L.total)=biplexMultNow ls (x t) (y t) := by
  simp [busMultComplexOutput,busMultComplexLaneValue,biplexMultNow,
    BusMultComplexLatency.total,delayed]

/-- The source registered mux uses the selector and data from the same input cycle. -/
theorem biplexMux_sample (n : ℕ) (ws : List ℕ) (L t : ℕ)
    (sel : ℕ → TV) (xs : ℕ → ℕ → TV) :
    busMuxOutput n ws L sel xs (t+L)=biplexMuxNow n ws (sel t) (fun k => xs k t) := by
  have h : busMuxLaneValue n ws L sel xs (t+L)=
      busMuxLaneValue n ws 0 (fun _ => sel t) (fun k _ => xs k t) 0 := by
    funext i
    simp [busMuxLaneValue,delayed]
  simp only [busMuxOutput,biplexMuxNow,h]

end Casper.FFT
