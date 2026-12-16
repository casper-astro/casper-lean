/-
  The static `casper_library_misc/power` masked subsystem.
  Source: casper-astro/mlib_devel m2021a at 0b8150e7eac330f9a32a30974579a92c6bc01218,
  casper_library/casper_library_misc.slx, block SID 107, system_107.xml,
  SHA-256 be1884e8bbf627a81d5f411c9f4f2fac9eb80a94a9afce9b82de8c6789ef16ab.
  This is the library block, not the different `power_behav.m` xBlock helper.
  The source drawing is transcribed here; this transcription has not been
  newly compared against a Simulink dump or simulation. The source correspondence
  is restricted to positive BitWidth: at zero the source configures c_to_ri with
  binary point -1, while its existing Lean model accepts natural binary points.
-/
import CasperLean.Blocks.Cosin

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Mask parameters. The library mask defaults to 18, 2, and 3 respectively. -/
structure PowerP where
  bitWidth : ℕ := 18
  addLatency : ℕ := 2
  multLatency : ℕ := 3
  deriving Repr

inductive PowerV | c | split | realSquare | imagSquare | adder | power
  deriving DecidableEq, Repr

def powerSplit (w : ℕ) : Prim :=
  .lib "casper_library_misc/c_to_ri"
    [("n_bits",toString w),("bin_pt",toString (w-1))] 1 2
    (Netlist.sem 64 (.ok (cToRi w (w-1))))

def powerName : PowerV → String
  | .c => "c" | .split => "c_to_ri" | .realSquare => "real_square"
  | .imagSquare => "imag_square" | .adder => "power_adder" | .power => "power"

/-- The stored library drawing, whose mask has no initialization script.
The source correspondence uses a positive bit width. -/
def powerDrawing (p : PowerP) : Netlist PowerV :=
  Netlist.mk
    [(.c,.inport 1),(.split,powerSplit p.bitWidth),
     (.realSquare,.mult p.multLatency false true),
     (.imagSquare,.mult p.multLatency false true),
     (.adder,.addSub false .unsigned (2*p.bitWidth+1) (2*(p.bitWidth : ℤ))
       .truncate .wrap p.addLatency),(.power,.outport 1)]
    [⟨.c,1,.split,1⟩,⟨.split,1,.realSquare,1⟩,⟨.split,1,.realSquare,2⟩,
     ⟨.split,2,.imagSquare,1⟩,⟨.split,2,.imagSquare,2⟩,
     ⟨.realSquare,1,.adder,1⟩,⟨.imagSquare,1,.adder,2⟩,⟨.adder,1,.power,1⟩]
    powerName

end Casper.Blocks
