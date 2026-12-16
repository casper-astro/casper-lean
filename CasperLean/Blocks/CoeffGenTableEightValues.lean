/- Actual eight-entry coefficient parent with its real packed-ROM cosin child. -/
import CasperLean.Blocks.CoeffGenTableEightInputs
import CasperLean.Blocks.CosinRunPackedValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The exact pair of machine-generated ROM components after all source pipeline stages. -/
def coeffGenEightValue (p : CoeffGenP) (rst en : ℕ → Bool) (t : ℕ) : TV :=
  ⟨{w:=2*p.coeffBitWidth},
    cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p rst en) 0 t * 2^p.coeffBitWidth +
      cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p rst en) 1 t⟩

private theorem cgEight_direct (p : CoeffGenP) : CosinRunPackedDirect (cgEightCosinP p) := by
  constructor <;> rfl

private theorem cgEight_bram (p : CoeffGenP) :
    (cgEightCosinP p).bram="BRAM" ∨ (cgEightCosinP p).bram="distributed RAM" := by
  by_cases h : (8:ℚ)*2*p.coeffBitWidth > (2:ℚ)^p.coeffsBitLimit
  · left; simp [cgEightCosinP,h]
  · right; simp [cgEightCosinP,h]

/-- Each actual cosin output is the precise nested ROM and delay result. -/
theorem coeffGenEight_lookup_value (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ)
    (controls : CoeffGenEightControls p ins T) (q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((cgtCosin (cgEightContext p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.coeffBitWidth,arith:=.signed,bp:=(p.coeffBitWidth-1 : ℕ)},
        cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p controls.rst controls.en) q t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (((coeffGenEightCosinSources p ins T).toArray)[0]?.bind (·[s]?)).getD none =
        some ⟨{w:=(cgEightCosinP p).tableBits},coeffGenEightTheta p controls.rst controls.en s⟩ := by
    rw [coeffGenEight_cosinsource_address]
    simpa [cgEightCosinP] using coeffGenEight_address_value p ins T controls s hs
  rw [coeffGenEight_lookup_sample p ins T t q hq]
  simpa [cgEightCosinP] using
    cosinRunPacked_sem_value (cgEightCosinP p) (by rfl) (by rfl)
      (coeffGenEightCosinSources p ins T).toArray T (coeffGenEightTheta p controls.rst controls.en) hi
      (cgEight_direct p) (by simp [cgEightCosinP]) (cgEight_bram p) 64 q t hq ht

private theorem cgEight_pack_value (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ)
    (controls : CoeffGenEightControls p ins T) (t : ℕ) (ht : t≤T) :
    ((cgtPack (cgEightContext p) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenEightValue p controls.rst controls.en t) := by
  let srcs := [cgtAt (cgtCosin (cgEightContext p) ins T) T 0,
    cgtAt (cgtCosin (cgEightContext p) ins T) T 1]
  let ty : Ty := {w:=p.coeffBitWidth,arith:=.signed,bp:=(p.coeffBitWidth-1 : ℕ)}
  let re := cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p controls.rst controls.en) 0 t
  let im := cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p controls.rst controls.en) 1 t
  have hr : (srcs.toArray[0]?.bind (·[t]?)).getD none = some ⟨ty,re⟩ := by
    simpa [srcs,ty,re,cgtAt,cgtNone,run_sample_default] using
      coeffGenEight_lookup_value p ins T controls 0 t (by omega) ht
  have hi : (srcs.toArray[1]?.bind (·[t]?)).getD none = some ⟨ty,im⟩ := by
    simpa [srcs,ty,im,cgtAt,cgtNone,run_sample_default] using
      coeffGenEight_lookup_value p ins T controls 1 t (by omega) ht
  have h := riToC_run_value T t srcs.toArray ⟨ty,re⟩ ⟨ty,im⟩ ht hr hi
  change ((runBlockStreams ins T coeffGenTablePack srcs)[0]?.bind (·[t]?)).getD none = _
  rw [show coeffGenTablePack = .lib "casper_library_misc/ri_to_c" [] 2 1
      (Netlist.sem 64 (pure riToC : Except String _)) from rfl,
    run_lib_sample ins T _ _ _ _ _ _ 0 t (by omega)]
  simpa [Netlist.sem,pure,Except.pure,coeffGenEightValue,ty,re,im,two_mul] using h

/-- The actual generated coeff_gen output, retaining exact ROM words and startup behavior. -/
theorem coeffGenEight_sem_value (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ)
    (controls : CoeffGenEightControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (cgEightParams p) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenEightValue p controls.rst controls.en t) := by
  rw [coeffGenEight_sem]
  cases ha : p.async <;> cases hm : p.misc <;>
    simpa [coeffGenTableRunStreams,cgEightContext,cgEightParams,ha,hm,cgtAt,cgtNone,run_sample_default] using
      cgEight_pack_value p ins T controls t ht

end Casper.Blocks
