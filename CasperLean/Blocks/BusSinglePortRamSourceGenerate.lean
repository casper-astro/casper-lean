/- Complete matched-vector source control, with an explicit numerical callback.
The callback stands for doubles2unsigned plus resolved Xilinx memory words.
Its errors, status, row count, column count, and payload are all retained.
The original frozen zero-only generator is not changed or identified with this
source-resolved generator. Scalar-vector broadcasting and initialized asynchronous RAM are outside this module. -/
import CasperLean.Blocks.BusSinglePortRamSourceLoop

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Extract the accepted matrix. The default is unreachable on every supported
successful loop, as proved by `busSpramSourceFinalOutput_spec`. -/
def busSpramSourceFinalOutput (s : BusSpramSourceLoopState) : BusSpramTranslationOutput :=
  s.output.getD ⟨0,0,fun r => Fin.elim0 r⟩

theorem busSpramSourceFinalOutput_spec (depth bits : ℕ) (optimization : String)
    (translate : BusSpramTranslator) (hb : 0<bits) (hcap : bits≤7344)
    (hshape : BusSpramTranslatorShape translate bits) (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout depth optimization translate=.ok final) :
    final.output=some (busSpramSourceFinalOutput final) ∧
    final.word∈[1,2,4,9,18,36] ∧
    (busSpramSourceFinalOutput final).columns=busSpramBankCount bits final.word ∧
    0<(busSpramSourceFinalOutput final).columns ∧
    (busSpramSourceFinalOutput final).columns*40≤8192 := by
  obtain ⟨out,hout,hw,hc,hp,hh⟩ :=
    busSpramSourceLayout_success depth bits optimization translate hb hcap hshape final h
  have he : busSpramSourceFinalOutput final=out := by simp [busSpramSourceFinalOutput,hout]
  rw [he]
  exact ⟨hout,hw,hc,hp,hh⟩

/-- Concrete architecture/translation-loop/drawing continuation. Proof arguments
restrict its domain; they do not discard callback failures or numeric words. -/
def busSpramSourceResolved (p : BusSinglePortRamZeroP) (_hsync : p.async=false)
    (translate : BusSpramTranslator) (hb : 0<busSpramZeroBits p)
    (hcap : busSpramZeroBits p≤7344)
    (hshape : BusSpramTranslatorShape translate (busSpramZeroBits p)) :
    Except String (Netlist BSR) :=
  match h : busSpramSourceLayout p.depth p.optimization translate with
  | .error e => .error e
  | .ok final => busSpramSourceSuffix p final.word (busSpramSourceFinalOutput final)
      (busSpramSourceFinalOutput_spec p.depth _ p.optimization translate hb hcap hshape final h).2.2.1

/-- Exact source failure propagation includes every prior translation attempt. -/
theorem busSpramSourceResolved_error (p : BusSinglePortRamZeroP) (hsync : p.async=false)
    (translate : BusSpramTranslator) (hb : 0<busSpramZeroBits p)
    (hcap : busSpramZeroBits p≤7344)
    (hshape : BusSpramTranslatorShape translate (busSpramZeroBits p)) (e : String)
    (h : busSpramSourceLayout p.depth p.optimization translate=.error e) :
    busSpramSourceResolved p hsync translate hb hcap hshape=.error e := by
  unfold busSpramSourceResolved
  split
  next e' he =>
    have hh := Except.error.inj (he.symm.trans h)
    subst e'
    rfl
  next final he => cases he.symm.trans h

/-- Successful complete control flow generates precisely the proved source
suffix at its actual selected width, dimensions and memory payload. -/
theorem busSpramSourceResolved_success (p : BusSinglePortRamZeroP) (hsync : p.async=false)
    (translate : BusSpramTranslator) (hb : 0<busSpramZeroBits p)
    (hcap : busSpramZeroBits p≤7344)
    (hshape : BusSpramTranslatorShape translate (busSpramZeroBits p))
    (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout p.depth p.optimization translate=.ok final) :
    busSpramSourceResolved p hsync translate hb hcap hshape =
      busSpramSourceSuffix p final.word (busSpramSourceFinalOutput final)
        (busSpramSourceFinalOutput_spec p.depth _ p.optimization translate
          hb hcap hshape final h).2.2.1 := by
  unfold busSpramSourceResolved
  split
  next e he => cases he.symm.trans h
  next final' he =>
    have hh := Except.ok.inj (he.symm.trans h)
    subst final'
    rfl

/-- The successful continuation runs the actual initialized banked graph,
including its real splitter, memories and final packer. -/
theorem busSpramSourceResolved_sem (p : BusSinglePortRamZeroP) (hsync : p.async=false)
    (translate : BusSpramTranslator) (hb : 0<busSpramZeroBits p)
    (hcap : busSpramZeroBits p≤7344)
    (hshape : BusSpramTranslatorShape translate (busSpramZeroBits p))
    (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout p.depth p.optimization translate=.ok final)
    (fuel T : ℕ) (ins : Array BszStream) :
    Netlist.sem fuel (busSpramSourceResolved p hsync translate hb hcap hshape) ins T =
      busSpramInitOutputs (busSpramSuffixParams p (busSpramSourceFinalOutput final)) final.word
        (busSpramResolvedInit (busSpramSuffixParams p (busSpramSourceFinalOutput final))
          final.word (busSpramSuffixImage p final.word (busSpramSourceFinalOutput final)
            (busSpramSourceFinalOutput_spec p.depth _ p.optimization translate
              hb hcap hshape final h).2.2.1)) ins T := by
  rw [busSpramSourceResolved_success p hsync translate hb hcap hshape final h]
  exact busSpramSourceSuffix_sem _ _ _ _
    (busSpramSourceFinalOutput_spec p.depth _ p.optimization translate
      hb hcap hshape final h).2.2.2.1 fuel T ins

/-- Matched explicit width/BP vectors use the original early checks before
entering the complete loop. Source correspondence uses `p.lanes=first::rest`. `inputColumns` is the original initialization
matrix width, not the translated bank count. -/
def busSpramSourceMatched (p : BusSinglePortRamZeroP) (hsync : p.async=false) (first : ℕ × ℤ)
    (rest : List (ℕ × ℤ)) (inputColumns : ℕ)
    (translate : BusSpramTranslator) (hb : 0<busSpramZeroBits p)
    (hcap : busSpramZeroBits p≤7344)
    (hshape : BusSpramTranslatorShape translate (busSpramZeroBits p)) :
    Except String (Netlist BSR) :=
  busSpramSourcePrefix first.1 (rest.map Prod.fst) (rest.length+1) inputColumns
    (fun _ => busSpramSourceResolved p hsync translate hb hcap hshape)

/-- On the matched positive-vector source branch, no scalar broadcasting or
error reordering occurs. The loop is the entire drawing continuation. -/
theorem busSpramSourceMatched_eq (p : BusSinglePortRamZeroP) (hsync : p.async=false) (first : ℕ × ℤ)
    (rest : List (ℕ × ℤ)) (hl : p.lanes=first::rest) (hf : 0<first.1)
    (translate : BusSpramTranslator) (hb : 0<busSpramZeroBits p)
    (hcap : busSpramZeroBits p≤7344)
    (hshape : BusSpramTranslatorShape translate (busSpramZeroBits p)) :
    busSpramSourceMatched p hsync first rest p.lanes.length translate hb hcap hshape =
      busSpramSourceResolved p hsync translate hb hcap hshape := by
  apply busSpramSourcePrefix_continue
  · omega
  · simp [hl]

/-- Prefix dimension failure precedes even a failing translator. -/
theorem busSpramSourceMatched_dimensions (p : BusSinglePortRamZeroP) (hsync : p.async=false) (first : ℕ × ℤ)
    (rest : List (ℕ × ℤ)) (cols : ℕ) (hf : 0<first.1)
    (hn : 0<rest.length) (hc : cols≠rest.length+1)
    (translate : BusSpramTranslator) (hb : 0<busSpramZeroBits p)
    (hcap : busSpramZeroBits p≤7344)
    (hshape : BusSpramTranslatorShape translate (busSpramZeroBits p)) :
    busSpramSourceMatched p hsync first rest cols translate hb hcap hshape =
      .error "The number of columns in initialisation vector must match the number of values in binary point and number of bits parameter specifications" := by
  apply busSpramSourcePrefix_dimensions
  · omega
  · simp only [List.length_map]
    exact ⟨⟨by omega,by omega⟩,Or.inl hc⟩

end Casper.Blocks
