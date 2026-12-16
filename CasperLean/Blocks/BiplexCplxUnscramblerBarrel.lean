/- The n_inputs=1 branch of casper_library/barrel_switcher_init.m at
0b8150e7eac330f9a32a30974579a92c6bc01218, SHA-256
70f18df844b952521d8a1385a5fe0d84a44b60bfb6ed143c87665fa967575ebc.
This is the actual child drawn twice by biplex_cplx_unscrambler. The slice uses
the source's `bit1=-0` and the library's default one-bit MSB-based slice.
The two data muxes, sync register and optional valid register are real primitives;
no ideal barrel behavior is substituted. No new Simulink validation is claimed. -/
import CasperLean.Core.Netlist
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

inductive BiplexBarrelV
  | sel | syncIn | syncOut | syncDelay
  | in1 | out1 | mux1 | in2 | out2 | mux2 | slice
  | en | valid | validDelay
  deriving DecidableEq, Repr

def biplexBarrelName : BiplexBarrelV → String
  | .sel => "sel" | .syncIn => "sync_in" | .syncOut => "sync_out"
  | .syncDelay => "Delay_sync" | .in1 => "In1" | .out1 => "Out1"
  | .mux1 => "Mux11" | .in2 => "In2" | .out2 => "Out2" | .mux2 => "Mux21"
  | .slice => "Slice1" | .en => "en" | .valid => "dvalid" | .validDelay => "den"

/-- Source nodes and wires for n_inputs=1, before clean_blocks. -/
def biplexBarrelRaw (async : Bool) : Netlist BiplexBarrelV :=
  ⟨[(.sel,.inport 1),(.syncIn,.inport 2),(.syncOut,.outport 1),(.syncDelay,.delay 1 true),
    (.in1,.inport 3),(.out1,.outport 2),(.mux1,.mux 2 1),
    (.in2,.inport 4),(.out2,.outport 3),(.mux2,.mux 2 1),(.slice,.sliceU 1 0 false)] ++
    if async then [(.en,.inport 5),(.valid,.outport 4),(.validDelay,.delay 1 true)] else [],
   [⟨.syncIn,1,.syncDelay,1⟩,⟨.syncDelay,1,.syncOut,1⟩,
    ⟨.sel,1,.slice,1⟩,⟨.slice,1,.mux1,1⟩,⟨.slice,1,.mux2,1⟩,
    ⟨.in1,1,.mux1,2⟩,⟨.in1,1,.mux2,3⟩,⟨.mux1,1,.out1,1⟩,
    ⟨.in2,1,.mux2,2⟩,⟨.in2,1,.mux1,3⟩,⟨.mux2,1,.out2,1⟩] ++
    if async then [⟨.en,1,.validDelay,1⟩,⟨.validDelay,1,.valid,1⟩] else [],
   biplexBarrelName⟩

/-- The exact n_inputs=1 generator, with its original cleanup. -/
def biplexBarrel (async : Bool) : Except String (Netlist BiplexBarrelV) :=
  .ok (biplexBarrelRaw async).clean

/-- All drawn destinations are driven, so cleanup preserves both source branches. -/
theorem biplexBarrelRaw_clean (async : Bool) :
    (biplexBarrelRaw async).clean=biplexBarrelRaw async := by
  cases async
  case false =>
    apply Netlist.clean_eq_self
    · intro blk prim hb j hj
      simp [biplexBarrelRaw] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
      all_goals simp only [Prim.arity] at hj
      all_goals have hj3 : j<3 := by omega
      all_goals interval_cases j <;> simp [biplexBarrelRaw,Netlist.driver] at *
    · intro blk prim hb
      simp [biplexBarrelRaw] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> simp [biplexBarrelRaw]

  case true =>
    apply Netlist.clean_eq_self
    · intro blk prim hb j hj
      simp [biplexBarrelRaw] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
      all_goals simp only [Prim.arity] at hj
      all_goals have hj3 : j<3 := by omega
      all_goals interval_cases j <;> simp [biplexBarrelRaw,Netlist.driver] at *
    · intro blk prim hb
      simp [biplexBarrelRaw] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> simp [biplexBarrelRaw]

@[simp] theorem biplexBarrel_generate (async : Bool) :
    biplexBarrel async=.ok (biplexBarrelRaw async) := by
  simp [biplexBarrel,biplexBarrelRaw_clean]

end Casper.Blocks
