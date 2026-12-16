/- Synchronous BRAM delay: the actual generated counter and read-before-write RAM. -/
import CasperLean.Blocks.Delay
import CasperLean.Core.LibraryStreamLemmas

namespace Casper.Blocks
open Casper.HW

/-- The synchronous configuration; `dsp` only selects the counter implementation. -/
def delayBramSyncParams (D L : ℕ) (dsp : Bool) : DelayBramP :=
  ⟨D, L, dsp, false⟩

def delayBramSyncCounterParams (D L : ℕ) (dsp : Bool) : List (String × String) :=
  [("cnt_type", "Count Limited"), ("operation", "Up"), ("cnt_to", toString (D-L-1)),
   ("start_count", "0"), ("cnt_by_val", "1"), ("en", "off"),
   ("use_behavioral_HDL", Prim.onOff (!dsp)), ("n_bits", toString (delayBramBitwidth D)),
   ("bin_pt", "0"), ("use_rpm", Prim.onOff dsp),
   ("implementation", if dsp then "DSP48" else "Fabric")]

def delayBramSyncRamParams (D L : ℕ) : List (String × String) :=
  [("depth", toString (2 ^ delayBramBitwidth D)), ("initVector", "0"),
   ("distributed_mem", "Block RAM"), ("write_mode", "Read Before Write"),
   ("en", "off"), ("optimize", "Area"), ("latency", toString L)]

private def dbName : DelayBramV → String
  | .din => "din" | .en => "en" | .const => "constant" | .counter => "counter"
  | .ram => "ram" | .dout => "dout" | .d k => s!"d{k}"

/-- Exactly the five blocks emitted by the synchronous branch, in their emitted order. -/
def delayBramSyncDrawing (D L : ℕ) (dsp : Bool) : Netlist DelayBramV where
  blocks := [(.din,.inport 1), (.const,.constant {w := 1, bool := true} 1 "1"),
    (.counter,.lib "xbsIndex_r4/Counter" (delayBramSyncCounterParams D L dsp) 0 1
      (countLimitedSem (delayBramBitwidth D) (D-L-1) false)),
    (.ram,.lib "xbsIndex_r4/Single Port RAM" (delayBramSyncRamParams D L) 3 1
      (spramSem (2 ^ delayBramBitwidth D) L false)), (.dout,.outport 1)]
  wires := [⟨.counter,1,.ram,1⟩, ⟨.din,1,.ram,2⟩,
    ⟨.const,1,.ram,3⟩, ⟨.ram,1,.dout,1⟩]
  name := dbName

theorem delayBramSync_generate (D L : ℕ) (dsp : Bool) (hD : L+1 < D) :
    delayBram (delayBramSyncParams D L dsp) = .ok (delayBramSyncDrawing D L dsp) := by
  have hzero : D ≠ 0 := by omega
  have hlarge : ¬ (D : ℤ) ≤ (L : ℤ)+1 := by omega
  simp [delayBram,delayBramSyncParams,delayBramSyncDrawing,
    delayBramSyncCounterParams,delayBramSyncRamParams,hzero,hlarge,Prim.onOff]
  rfl

/-- All used ring addresses fit the physical RAM and the drawn counter width. -/
theorem delayBramBitwidth_fits (D : ℕ) : D ≤ 2 ^ delayBramBitwidth D := by
  have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (D-1)
  rw [← Nat.log2_eq_log_two] at h
  have hpow : 2 ^ (Nat.log2 (D-1)+1) ≤ 2 ^ delayBramBitwidth D := by
    apply Nat.pow_le_pow_right (by omega)
    exact le_max_right _ _
  omega

theorem delayBramSync_limit_fits (D L : ℕ) (hD : L+1 < D) :
    D-L-1 < 2 ^ delayBramBitwidth D := by
  have := delayBramBitwidth_fits D
  omega

private theorem db_p_din (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).prim .din = some (.inport 1) := by
  simp [Netlist.prim,delayBramSyncDrawing]

private theorem db_p_const (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).prim .const =
      some (.constant {w := 1, bool := true} 1 "1") := by
  simp [Netlist.prim,delayBramSyncDrawing]

private theorem db_p_counter (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).prim .counter =
      some (.lib "xbsIndex_r4/Counter" (delayBramSyncCounterParams D L dsp) 0 1
        (countLimitedSem (delayBramBitwidth D) (D-L-1) false)) := by
  simp [Netlist.prim,delayBramSyncDrawing]

private theorem db_p_ram (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).prim .ram =
      some (.lib "xbsIndex_r4/Single Port RAM" (delayBramSyncRamParams D L) 3 1
        (spramSem (2 ^ delayBramBitwidth D) L false)) := by
  simp [Netlist.prim,delayBramSyncDrawing]

private theorem db_p_out (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).prim .dout = some (.outport 1) := by
  simp [Netlist.prim,delayBramSyncDrawing]

private theorem db_w_addr (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).driver .ram 1 = some (.counter,1) := by
  simp [Netlist.driver,delayBramSyncDrawing]

private theorem db_w_data (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).driver .ram 2 = some (.din,1) := by
  simp [Netlist.driver,delayBramSyncDrawing]

private theorem db_w_we (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).driver .ram 3 = some (.const,1) := by
  simp [Netlist.driver,delayBramSyncDrawing]

private theorem db_w_out (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).driver .dout 1 = some (.ram,1) := by
  simp [Netlist.driver,delayBramSyncDrawing]

end Casper.Blocks
