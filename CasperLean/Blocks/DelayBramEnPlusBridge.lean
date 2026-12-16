/- The old reorder data helper is the data projection of the actual static drawing
on its power-of-two, at-least-four-word source domain. Valid is a separate output. -/
import CasperLean.Blocks.DelayBramEnPlusRunProofs
import CasperLean.Blocks.MemoryPrefixProofs
import CasperLean.Blocks.Reorder

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem bpeAt_lib_one (ins : Array BpeStream) (T : ℕ)
    (ref : String) (ps : List (String × String)) (nin : ℕ)
    (sem : Array BpeStream → ℕ → BpeOutputs) (srcs : List BpeStream) :
    bpeAt (runBlockStreams ins T (.lib ref ps nin 1 sem) srcs) T 0 =
      (sem srcs.toArray T)[0]?.getD (Array.replicate (T+1) none) := by
  simp [bpeAt,runBlockStreams]

private theorem bpeInput_lookup (ins : Array BpeStream) (T k s : ℕ) (hs : s≤T) :
    (bpeAt (bpeInput ins T k) T 0).getD s none=(ins.getD k #[]).getD s none := by
  rw [show (ins.getD k #[]).getD s none=spramInput ins k s from rfl,spramInput_eq_sample]
  simp [bpeAt,bpeInput,runBlockStreams,Array.getD_eq_getD_getElem?,show s<T+1 by omega]

private theorem bpeCount_eq (D : ℕ) (ins : Array BpeStream) (T : ℕ) :
    bpeAt (bpeCount D ins T) T 0=
      (countLimitedSem (delayBramBitwidth D) (D-1) true #[ins.getD 1 #[]] T).getD 0 #[] := by
  have hc := countLimitedSem_prefix (delayBramBitwidth D) (D-1) T true
    #[bpeAt (bpeInput ins T 1) T 0] #[ins.getD 1 #[]] (by
      intro s hs
      simpa [spramInput] using bpeInput_lookup ins T 1 s hs)
  unfold bpeCount delayBramEnPlusCounter
  rw [bpeAt_lib_one]
  change ((countLimitedSem (delayBramBitwidth D) (D-1) true
    #[bpeAt (bpeInput ins T 1) T 0] T)[0]?).getD (Array.replicate (T+1) none)=_
  rw [hc]
  simp only [countLimitedSem_eq]
  rfl

/-- The exact data projection used by reorder, with its helper's narrower
width/depth formulas justified explicitly. Input samples may be absent or change type. -/
theorem delayBramEnPlus_helper_data (D L fuel : ℕ) (ins : Array BpeStream) (T : ℕ)
    (hw : 2≤Nat.log2 (D-1)+1) (hd : 2^(Nat.log2 (D-1)+1)=D) :
    (Netlist.sem fuel (.ok (delayBramEnPlusDrawing D L)) ins T)[0]?=
      (delayBramEnPlusSem D L ins T)[0]? := by
  have hwidth : delayBramBitwidth D=max 1 (Nat.log2 (D-1)+1) := by
    simp [delayBramBitwidth,Nat.max_eq_right hw]
  have hdepth : 2^delayBramBitwidth D=D := by
    simpa [delayBramBitwidth,Nat.max_eq_right hw] using hd
  let cnt := (countLimitedSem (delayBramBitwidth D) (D-1) true #[ins.getD 1 #[]] T).getD 0 #[]
  have hc : bpeAt (bpeCount D ins T) T 0=cnt := bpeCount_eq D ins T
  have hr := spramSem_prefix D L T false
    #[bpeAt (bpeCount D ins T) T 0,bpeAt (bpeInput ins T 0) T 0,bpeAt (bpeInput ins T 1) T 0]
    #[cnt,ins.getD 0 #[],ins.getD 1 #[]] (by
      intro j hj s hs
      interval_cases j
      · simp [spramInput,hc]
      · simpa [spramInput] using bpeInput_lookup ins T 0 s hs
      · simpa [spramInput] using bpeInput_lookup ins T 1 s hs
      · simp [spramInput])
  have hrOut : bpeAt (bpeRam D L ins T) T 0=
      (spramSem D L false #[cnt,ins.getD 0 #[],ins.getD 1 #[]] T).getD 0 #[] := by
    unfold bpeRam delayBramEnPlusRam
    rw [bpeAt_lib_one]
    change ((spramSem (2^delayBramBitwidth D) L false
      #[bpeAt (bpeCount D ins T) T 0,bpeAt (bpeInput ins T 0) T 0,
        bpeAt (bpeInput ins T 1) T 0] T)[0]?).getD (Array.replicate (T+1) none)=_
    rw [hdepth,hr]
    simp only [spramSem_trace]
    rfl
  rw [delayBramEnPlusDrawing_sem]
  change some (bpeAt (bpeRam D L ins T) T 0)=_
  rw [hrOut]
  simp only [delayBramEnPlusSem,←hwidth]
  change some ((spramSem D L false #[cnt,ins.getD 0 #[],ins.getD 1 #[]] T).getD 0 #[])=
    (spramSem D L false #[cnt,ins.getD 0 #[],ins.getD 1 #[]] T)[0]?
  rw [spramSem_trace]
  rfl

end Casper.Blocks
