/- Discharge source layout/stage shape obligations using the actual packing loop.
Numerical column conversion, Float-mask resolution and final word interpretation
remain explicit. No identity involving the original Float zeros is assumed. -/
import CasperLean.Blocks.BusSinglePortRamPackTranslator
import CasperLean.Blocks.FftStageNSyncBramSourceGenerated

namespace Casper.Blocks

private theorem pack_attempt_mem (s : BusSpramSourceLoopState)
    (h : s.word∈[1,2,4,9,18,36]) : busSpramSourceAttempt s∈[1,2,4,9,18,36] := by
  unfold busSpramSourceAttempt
  split
  · unfold busSpramNextWord
    split_ifs <;> simp
  · exact h

/-- A row-preserving translator retains the input matrix rows throughout the
actual layout attempts, even when multiple word widths are tried. -/
theorem BusSpramSourceLoopTrace.rows {translate : BusSpramTranslator} (rows : ℕ)
    (hrows : ∀ w∈[1,2,4,9,18,36], ∀ reply, translate w=.ok reply → reply.output.rows=rows)
    {s final : BusSpramSourceLoopState} (h : BusSpramSourceLoopTrace translate s (.ok final))
    (hw : s.word∈[1,2,4,9,18,36])
    (hs : ∀ out, s.output=some out → out.rows=rows) :
    ∀ out, final.output=some out → out.rows=rows := by
  generalize hr : Except.ok final=result at h
  induction h with
  | done s hc => cases Except.ok.inj hr; exact hs
  | callbackError s hc e he => cases hr
  | statusError s hc reply he he0 => cases hr
  | next s hc reply he he0 result tail ih =>
    apply ih (pack_attempt_mem s hw) _ hr
    intro out hout
    cases Option.some.inj hout
    exact hrows _ (pack_attempt_mem s hw) reply he

/-- The original layout loop, fed by the actual resolved-integer packing
translator, retains the original matrix rows without a callback row premise. -/
theorem busSpramPackLayout_rows (depth rows : ℕ) (optimization : String)
    (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve)
    (hb : 0<widths.sum) (hcap : widths.sum ≤ 7344) (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout depth optimization
      (busSpramPackTranslator rows widths binPoints toUnsigned mask resolve)=.ok final) :
    (busSpramSourceFinalOutput final).rows=rows := by
  let translate := busSpramPackTranslator rows widths binPoints toUnsigned mask resolve
  have hshape : BusSpramTranslatorShape translate widths.sum :=
    busSpramPackTranslator_shape rows widths binPoints toUnsigned mask resolve
  obtain ⟨result,hr⟩ := busSpramSourceLoop_terminates translate widths.sum hb hcap hshape
    ⟨busSpramInitialWordSize depth optimization,none⟩ (busSpramInitialWordSize_mem depth optimization)
  have he : result=.ok final := hr.actual.symm.trans h
  subst result
  have hv := hr.rows rows (by
    intro w hw reply hh
    have hp : 0<w := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hw; omega
    exact (busSpramPackTranslator_success rows widths binPoints toUnsigned mask resolve w hp reply hh).2.1)
    (busSpramInitialWordSize_mem depth optimization) (by simp)
  exact hv _ (busSpramSourceFinalOutput_spec depth widths.sum optimization translate hb hcap
    hshape final h).1

/-- Complete resolved translator for the exact stage's matched repeated width
and binary-point vectors. `toUnsigned` supplies the resolved numeric prefix for
that source initialization matrix; no numerical value is prescribed here. -/
def fsbPackedTranslator (p : FftStageNP)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) : BusSpramTranslator :=
  busSpramPackTranslator (fftStageNDepth p) ((fftStageNBramParams p).lanes.map Prod.fst)
    ((fftStageNBramParams p).lanes.map Prod.snd) toUnsigned mask resolve

/-- Shape and rows in the source-stage execution are now proved from the
packing loop. Only actual complete execution success and the explicit numeric
resolution callbacks remain; earlier callback failures are still propagated. -/
def fsbPackedSourceExecution (p : FftStageNP) (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hcap : busSpramZeroBits (fftStageNBramParams p) ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout (fftStageNDepth p) "Speed"
      (fsbPackedTranslator p toUnsigned mask resolve)=.ok final) : FftStageNBramSourceExecution p where
  translate := fsbPackedTranslator p toUnsigned mask resolve
  inputsPositive := hn
  widthPositive := hw
  capacity := hcap
  shape := busSpramPackTranslator_shape _ _ _ _ _ _
  final := final
  success := h
  rows := by
    apply busSpramPackLayout_rows (fftStageNDepth p) (fftStageNDepth p) "Speed"
      ((fftStageNBramParams p).lanes.map Prod.fst) ((fftStageNBramParams p).lanes.map Prod.snd)
      toUnsigned mask resolve _ hcap final h
    simp only [fftStageNBramParams,List.map_replicate,List.sum_replicate]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hn) hw

/-- The complete callback passed to the source layout has its required bank
column shape by proof, not by an external translator-shape assumption. -/
theorem fsbPackedTranslator_shape (p : FftStageNP)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) :
    BusSpramTranslatorShape (fsbPackedTranslator p toUnsigned mask resolve)
      (busSpramZeroBits (fftStageNBramParams p)) :=
  busSpramPackTranslator_shape _ _ _ _ _ _

end Casper.Blocks
