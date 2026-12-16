/- Actual source layout success from resolved numerical callback success.
The architecture loop and every attempted width remain the original source
algorithm; no complete-loop-success premise is retained by the stage execution
constructor. Float/mask/final interpretation boundaries remain explicit. -/
import CasperLean.Blocks.BusSinglePortRamPackSuccess
import CasperLean.Blocks.BusSinglePortRamPackBinding

namespace Casper.Blocks

private theorem attempt_mem (s : BusSpramSourceLoopState)
    (h : s.word∈[1,2,4,9,18,36]) : busSpramSourceAttempt s∈[1,2,4,9,18,36] := by
  unfold busSpramSourceAttempt
  split
  · unfold busSpramNextWord
    split_ifs <;> simp
  · exact h

/-- A finite actual layout trace cannot fail if each allowed width's translator
call succeeds with the source zero status. Every attempted width is retained. -/
theorem BusSpramSourceLoopTrace.success {translate : BusSpramTranslator}
    (ht : ∀ w∈[1,2,4,9,18,36], ∃ reply, translate w=.ok reply ∧ reply.status=0)
    {s : BusSpramSourceLoopState} {result : Except String BusSpramSourceLoopState}
    (trace : BusSpramSourceLoopTrace translate s result)
    (hw : s.word∈[1,2,4,9,18,36]) : ∃ final, result=.ok final := by
  induction trace with
  | done s hc => exact ⟨s,rfl⟩
  | callbackError s hc e he =>
    obtain ⟨reply,hr,_⟩ := ht _ (attempt_mem s hw)
    rw [hr] at he
    contradiction
  | statusError s hc reply he hs =>
    obtain ⟨reply',hr,hstatus⟩ := ht _ (attempt_mem s hw)
    have hh := Except.ok.inj (he.symm.trans hr)
    subst reply'
    exact (hs hstatus).elim
  | next s hc reply he hs result tail ih => exact ih (attempt_mem s hw)

/-- Numerical callback success plus the source capacity bound forces the whole
actual architecture/packing loop to return a final matrix. -/
theorem busSpramPackLayout_succeeds (depth rows : ℕ) (optimization : String)
    (widths : List ℕ) (binPoints : List ℤ) (hd : widths.length=binPoints.length)
    (hb : 0<widths.sum) (hcap : widths.sum ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (hv : ∃ values, toUnsigned ()=.ok values)
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (resolve : BusSpramPackResolve) :
    ∃ final, busSpramSourceLayout depth optimization
      (busSpramPackTranslator rows widths binPoints toUnsigned mask resolve)=.ok final := by
  let translate := busSpramPackTranslator rows widths binPoints toUnsigned mask resolve
  obtain ⟨result,trace⟩ := busSpramSourceLoop_terminates translate widths.sum hb hcap
    (busSpramPackTranslator_shape rows widths binPoints toUnsigned mask resolve)
    ⟨busSpramInitialWordSize depth optimization,none⟩ (busSpramInitialWordSize_mem depth optimization)
  obtain ⟨final,hfinal⟩ := trace.success (by
    intro w hw
    have hp : 0<w ∧ w ≤ 64 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      omega
    obtain ⟨reply,hr,hs,_,_⟩ := busSpramPackTranslator_succeeds rows widths binPoints hd
      toUnsigned hv mask hm resolve w hp.1 hp.2
    exact ⟨reply,hr,hs⟩) (busSpramInitialWordSize_mem depth optimization)
  exact ⟨final,trace.actual.trans hfinal⟩

/-- The source-stage execution is constructed from successful primitive numeric
callbacks alone. Matrix shape, rows, and complete layout success are proved;
there is no assumption that the whole source loop already returned success. -/
noncomputable def fsbPackedSourceExecutionOfCallbacks (p : FftStageNP)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hcap : busSpramZeroBits (fftStageNBramParams p) ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (hv : ∃ values, toUnsigned ()=.ok values)
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (resolve : BusSpramPackResolve) : FftStageNBramSourceExecution p := by
  have hb : 0<((fftStageNBramParams p).lanes.map Prod.fst).sum := by
    simp only [fftStageNBramParams,List.map_replicate,List.sum_replicate]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hn) hw
  have hd : ((fftStageNBramParams p).lanes.map Prod.fst).length=
      ((fftStageNBramParams p).lanes.map Prod.snd).length := by simp
  have hex := busSpramPackLayout_succeeds (fftStageNDepth p) (fftStageNDepth p) "Speed"
    ((fftStageNBramParams p).lanes.map Prod.fst) ((fftStageNBramParams p).lanes.map Prod.snd)
    hd hb hcap toUnsigned hv mask hm resolve
  exact fsbPackedSourceExecution p hn hw hcap toUnsigned mask resolve
    (Classical.choose hex) (Classical.choose_spec hex)

/-- The constructed stage keeps exactly the resolved packing translator, rather
than substituting a successful oracle or numerical zero image. -/
theorem fsbPackedSourceExecutionOfCallbacks_translate (p : FftStageNP)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hcap : busSpramZeroBits (fftStageNBramParams p) ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (hv : ∃ values, toUnsigned ()=.ok values)
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (resolve : BusSpramPackResolve) :
    (fsbPackedSourceExecutionOfCallbacks p hn hw hcap toUnsigned hv mask hm resolve).translate=
      fsbPackedTranslator p toUnsigned mask resolve := rfl

end Casper.Blocks
