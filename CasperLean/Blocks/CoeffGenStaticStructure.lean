/- Exact singleton-coefficient branch of the generated coeff_gen drawing. -/
import CasperLean.Blocks.CoeffGen
import CasperLean.Core.StructureLemmas
import CasperLean.Blocks.BusRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def coeffGenStaticName : CG → String
  | .rst => "rst" | .en => "en" | .misci => "misci" | .riToC => "ri_to_c" | .w => "w"
  | .dvalid => "dvalid" | .misco => "misco" | .terminator => "Terminator" | .re => "real"
  | .im => "imaginary" | .counter => "Counter" | .slice => "Slice" | .concat => "Concat"
  | .bitReverse => "bit_reverse" | .cosin => "cosin" | .slice1 => "Slice1" | .slice2 => "Slice2"

/-- Source-declared signed fixed-point format of each constant. -/
def coeffGenStaticTy (p : CoeffGenP) : Ty :=
  {w := p.coeffBitWidth,arith := .signed,bp := (p.coeffBitWidth : ℤ)-1}

/-- Exact machine-computed source real constant, including its original mask text. -/
def coeffGenStaticReal (p : CoeffGenP) (k : ℤ) : Prim :=
  .constant (coeffGenStaticTy p) (staticCoeffStr p.FFTSize p.coeffBitWidth k).1.2
    (staticCoeffStr p.FFTSize p.coeffBitWidth k).1.1 (some "Signed (2's comp)")

/-- Exact machine-computed source imaginary constant. -/
def coeffGenStaticImag (p : CoeffGenP) (k : ℤ) : Prim :=
  .constant (coeffGenStaticTy p) (staticCoeffStr p.FFTSize p.coeffBitWidth k).2.2
    (staticCoeffStr p.FFTSize p.coeffBitWidth k).2.1 (some "Signed (2's comp)")

def coeffGenStaticPack : Prim :=
  .lib "casper_library_misc/ri_to_c" [] 2 1 (Netlist.sem 64 (pure riToC : Except String _))

def coeffGenStaticTerm : Prim := .lib "Terminator" [] 1 0 (fun _ _ => #[])

/-- Uncleaned source graph, including actual async/misc passthroughs. -/
def coeffGenStaticDrawing (p : CoeffGenP) (k : ℤ) : Netlist CG where
  blocks := [(.rst,.inport 1),(.riToC,coeffGenStaticPack),(.w,.outport 1)] ++
    (if p.async then [(.en,.inport 2),(.dvalid,.outport 2)] else []) ++
    (if p.misc then [(.misci,.inport (if p.async then 3 else 2)),
      (.misco,.outport (if p.async then 3 else 2))] else []) ++
    [(.terminator,coeffGenStaticTerm),(.re,coeffGenStaticReal p k),(.im,coeffGenStaticImag p k)]
  wires := [⟨.riToC,1,.w,1⟩,⟨.rst,1,.terminator,1⟩,⟨.re,1,.riToC,1⟩,⟨.im,1,.riToC,2⟩] ++
    (if p.misc then [⟨.misci,1,.misco,1⟩] else []) ++
    (if p.async then [⟨.en,1,.dvalid,1⟩] else [])
  name := coeffGenStaticName

/-- Singleton branch before the initializer's cleanup. The optional lookup-table
semantics is irrelevant in this source branch. -/
theorem coeffGenStatic_eq_clean (p : CoeffGenP) (k : ℤ) (hfft : 0 < p.FFTSize)
    (hk : p.coeffs = [k]) (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    coeffGen p override = .ok (coeffGenStaticDrawing p k).clean := by
  cases h : staticCoeffStr p.FFTSize p.coeffBitWidth k with
  | mk a b =>
    cases a with
    | mk rs rr =>
      cases b with
      | mk is ir =>
        cases ha : p.async <;> cases hm : p.misc <;>
          simp [coeffGen,hfft.ne',hk,h,ha,hm,coeffGenStaticDrawing,coeffGenStaticPack,
            coeffGenStaticTerm,coeffGenStaticReal,coeffGenStaticImag,coeffGenStaticTy,
            pure,Except.pure]
        all_goals rfl

/-- All singleton-branch source blocks and wires survive the actual cleanup. -/
theorem coeffGenStaticDrawing_clean (p : CoeffGenP) (k : ℤ) :
    (coeffGenStaticDrawing p k).clean = coeffGenStaticDrawing p k := by
  apply Netlist.clean_eq_self
  · intro b prim hb j hj
    cases b <;> cases ha : p.async <;> cases hm : p.misc <;>
      simp [coeffGenStaticDrawing,ha,hm] at hb
    all_goals subst prim
    all_goals simp [coeffGenStaticPack,coeffGenStaticTerm,coeffGenStaticReal,
      coeffGenStaticImag,Prim.arity] at hj
    all_goals have hbnd : j < 2 := by omega
    all_goals interval_cases j <;> simp [coeffGenStaticDrawing,ha,hm,Netlist.driver] at *
  · intro b prim hb
    cases b <;> cases ha : p.async <;> cases hm : p.misc <;>
      simp [coeffGenStaticDrawing,ha,hm] at hb
    all_goals simp [coeffGenStaticDrawing,ha,hm]

/-- The source generator returns the exact singleton drawing. -/
theorem coeffGenStatic_generate (p : CoeffGenP) (k : ℤ) (hfft : 0 < p.FFTSize)
    (hk : p.coeffs = [k]) (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    coeffGen p override = .ok (coeffGenStaticDrawing p k) := by
  rw [coeffGenStatic_eq_clean p k hfft hk override,coeffGenStaticDrawing_clean]

end Casper.Blocks
