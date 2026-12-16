/- Static `delay_bram_en_plus` subsystem from casper_library_delays.slx,
system_104, casper-astro/mlib_devel 0b8150e7eac330f9a32a30974579a92c6bc01218.
SLX SHA-256 dcdb6e059f6affb09214f1020b7c250e82c8e5f39983abf8bfd3cbae73031211.

The mask computes BitWidth=max(ceil(log2(DelayLen)),2). The count-limited
counter is enabled; the read-before-write RAM and valid register are not.
Both physical outputs and the exact seven-node source order are retained.
The counter/RAM use the existing primitive semantics, as in Delay.lean.
Source correspondence requires positive DelayLen; no new simulation is claimed.
-/
import CasperLean.Blocks.Delay
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

inductive DelayBramEnPlusV | din | en | counter | validDelay | ram | dout | valid
  deriving DecidableEq, Repr

def delayBramEnPlusName : DelayBramEnPlusV → String
  | .din => "din" | .en => "en" | .counter => "Counter" | .validDelay => "Delay"
  | .ram => "Single Port RAM" | .dout => "dout" | .valid => "valid"

def delayBramEnPlusCounter (D : ℕ) : Prim :=
  .lib "xbsIndex_r4/Counter"
    [("cnt_type","Count Limited"),("cnt_to",toString (D-1)),("operation","Up"),
     ("start_count","0"),("cnt_by_val","1"),("arith_type","Unsigned"),
     ("n_bits",toString (delayBramBitwidth D)),("bin_pt","0"),
     ("load_pin","off"),("rst","off"),("en","on"),
     ("use_behavioral_HDL","off"),("implementation","Fabric"),("use_rpm","off")]
    1 1 (countLimitedSem (delayBramBitwidth D) (D-1) true)

def delayBramEnPlusRam (D L : ℕ) : Prim :=
  .lib "xbsIndex_r4/Single Port RAM"
    [("depth",toString (2^delayBramBitwidth D)),("initVector","0"),
     ("distributed_mem","Block RAM"),("write_mode","Read Before Write"),
     ("rst","off"),("init_reg","0"),("en","off"),
     ("optimize_latency","off"),("latency",toString L),("optimize","Area")]
    3 1 (spramSem (2^delayBramBitwidth D) L false)

/-- The original static subsystem, including the unenabled valid delay. -/
def delayBramEnPlusDrawing (D L : ℕ) : Netlist DelayBramEnPlusV :=
  ⟨[(.din,.inport 1),(.en,.inport 2),(.counter,delayBramEnPlusCounter D),
    (.validDelay,.delay L false),(.ram,delayBramEnPlusRam D L),
    (.dout,.outport 1),(.valid,.outport 2)],
   [⟨.ram,1,.dout,1⟩,⟨.counter,1,.ram,1⟩,⟨.din,1,.ram,2⟩,
    ⟨.en,1,.ram,3⟩,⟨.en,1,.counter,1⟩,⟨.en,1,.validDelay,1⟩,
    ⟨.validDelay,1,.valid,1⟩],delayBramEnPlusName⟩

/-- Every input is driven in the source static drawing. -/
theorem delayBramEnPlusDrawing_clean (D L : ℕ) :
    (delayBramEnPlusDrawing D L).clean=delayBramEnPlusDrawing D L := by
  apply Netlist.clean_eq_self
  · intro b p hp j hj
    simp [delayBramEnPlusDrawing] at hp
    rcases hp with h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩
    all_goals simp [delayBramEnPlusCounter,delayBramEnPlusRam,Prim.arity] at hj
    all_goals have hj3 : j<3 := by omega
    all_goals interval_cases j <;> simp [delayBramEnPlusDrawing,Netlist.driver] at *
  · intro b p hp
    simp [delayBramEnPlusDrawing] at hp
    rcases hp with h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;>
      simp [delayBramEnPlusDrawing]

end Casper.Blocks
