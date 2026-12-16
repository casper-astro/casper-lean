/- Complete source-resolved RAM generation bound into the synchronous FFT stage.
The actual layout loop and matched-vector prefix precede binding the translated
matrix. Numeric translation remains an explicit callback boundary; neither the
callback's words nor the frozen zero-only FFT generator are redefined here. -/
import CasperLean.Blocks.BusSinglePortRamSourceGenerate
import CasperLean.Blocks.FftStageNSyncBramInitFrameValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- A successful source callback execution with the original input matrix
shape. Payload is unrestricted; row preservation is a callback shape fact. -/
structure FftStageNBramSourceExecution (p : FftStageNP) where
  translate : BusSpramTranslator
  inputsPositive : 0<p.nInputs
  widthPositive : 0<p.inputBitWidth
  capacity : busSpramZeroBits (fftStageNBramParams p)≤7344
  shape : BusSpramTranslatorShape translate (busSpramZeroBits (fftStageNBramParams p))
  final : BusSpramSourceLoopState
  success : busSpramSourceLayout (fftStageNDepth p) "Speed" translate=.ok final
  rows : (busSpramSourceFinalOutput final).rows=fftStageNDepth p

private theorem fsbSourceBits_pos (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    0<busSpramZeroBits (fftStageNBramParams p) := by
  simp only [busSpramZeroBits,fftStageNBramParams,List.map_replicate,List.sum_replicate]
  exact Nat.mul_pos (Nat.mul_pos (by omega) e.inputsPositive) e.widthPositive

def fsbSourceGeneratedChild (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    Except String (Netlist BSR) :=
  busSpramSourceMatched (fftStageNBramParams p) rfl (p.inputBitWidth,fftStageNBinPt p)
    (List.replicate (2*p.nInputs-1) (p.inputBitWidth,fftStageNBinPt p)) (2*p.nInputs)
    e.translate (fsbSourceBits_pos p e) e.capacity e.shape

private theorem fsbSourceGenerated_cols (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    (busSpramSourceFinalOutput e.final).columns=busSpramZeroCount (fftStageNBramParams p) e.final.word :=
  (busSpramSourceFinalOutput_spec _ _ _ e.translate (fsbSourceBits_pos p e)
    e.capacity e.shape e.final e.success).2.2.1

private theorem fsbSourceGenerated_nonempty (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    0<(busSpramSourceFinalOutput e.final).columns :=
  (busSpramSourceFinalOutput_spec _ _ _ e.translate (fsbSourceBits_pos p e)
    e.capacity e.shape e.final e.success).2.2.2.1

/-- The complete child generator, including its original prechecks and every
translation attempt, is exactly the same successful source suffix. -/
theorem fsbSourceGeneratedChild_eq (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    fsbSourceGeneratedChild p e=busSpramSourceSuffix (fftStageNBramParams p) e.final.word
      (busSpramSourceFinalOutput e.final) (fsbSourceGenerated_cols p e) := by
  have hn : 0<2*p.nInputs := Nat.mul_pos (by omega) e.inputsPositive
  have hl : (fftStageNBramParams p).lanes=(p.inputBitWidth,fftStageNBinPt p)::
      List.replicate (2*p.nInputs-1) (p.inputBitWidth,fftStageNBinPt p) := by
    change List.replicate (2*p.nInputs) _=_
    conv_lhs => rw [show 2*p.nInputs=(2*p.nInputs-1)+1 by omega,List.replicate_succ]
  have he := busSpramSourceMatched_eq (fftStageNBramParams p) rfl
    (p.inputBitWidth,fftStageNBinPt p) _ hl e.widthPositive e.translate
    (fsbSourceBits_pos p e) e.capacity e.shape
  simp only [fftStageNBramParams,List.length_replicate] at he
  change fsbSourceGeneratedChild p e=_ at he
  rw [he]
  exact busSpramSourceResolved_success _ rfl _ _ _ _ e.final e.success

/-- Original stage graph binder, now calling the complete source-resolved RAM
generator instead of an abstract source suffix or unrelated child semantics. -/
def fftStageNSyncBramSourceGenerated (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    FftStageNSyncBramContext :=
  {p:=p,ram:=Netlist.sem 64 (fsbSourceGeneratedChild p e),
    sync:=Netlist.sem 64 (syncDelay "sync_delay" (fftStageNDepth p)),
    butterfly:=Netlist.sem 64 (butterfly (fftStageNButterfly p))}

theorem fftStageNSyncBramSourceGenerated_eq (p : FftStageNP) (e : FftStageNBramSourceExecution p) :
    fftStageNSyncBramSourceGenerated p e=
      fftStageNSyncBramSourceBound p e.final.word (busSpramSourceFinalOutput e.final)
        (fsbSourceGenerated_cols p e) := by
  simp only [fftStageNSyncBramSourceGenerated,fftStageNSyncBramSourceBound,fsbSourceGeneratedChild_eq]

/-- The source stage's original nodes/wires/masks use this exact generated
RAM child; no alternative stage drawing or scheduling order is substituted. -/
theorem fftStageNSyncBramSourceGenerated_raw (p : FftStageNP) (e : FftStageNBramSourceExecution p)
    (ha : p.async=false) (hb : fftStageNUsesBram p=true) (delay : FftStageSem) :
    fftStageNRaw p delay (fftStageNSyncBramSourceGenerated p e).ram
      (fftStageNSyncBramSourceGenerated p e).sync
      (fftStageNSyncBramSourceGenerated p e).butterfly =
      fsbRaw (fftStageNSyncBramSourceGenerated p e) :=
  fftStageNRaw_sync_bram (fftStageNSyncBramSourceGenerated p e) ha hb delay

/-- Full optional-stream runner of the original ordered stage graph with the
complete source-generated RAM child and the actual sync/butterfly children. -/
theorem fftStageNSyncBramSourceGenerated_sem (p : FftStageNP) (e : FftStageNBramSourceExecution p)
    (fuel : ℕ) (ins : Array FSBStream) (T : ℕ) :
    Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceGenerated p e)).clean) ins T=
      fftStageNSyncBramStreams (fftStageNSyncBramInitialized p e.final.word
        (fsbSourceInit p e.final.word (busSpramSourceFinalOutput e.final) (fsbSourceGenerated_cols p e))) ins T := by
  rw [fftStageNSyncBramSourceGenerated_eq]
  exact fftStageNSyncBramSourceBound_sem p e.final.word _ _ e.rows
    (fsbSourceGenerated_nonempty p e) fuel ins T

/-- Settled physical stage data are independent of the callback's initial
words, after the real source-selected memory and arithmetic cutoff. -/
theorem fftStageNSyncBramSourceGenerated_data_after (p : FftStageNP)
    (e : FftStageNBramSourceExecution p) (d : FftStageNSyncBramInitDomain p e.final.word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage≤tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hcut : fsbInitSourceCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceGenerated p e)).clean) ins T)[port]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramSourceGenerated_eq]
  exact fftStageNSyncBramSourceBound_sem_data_after p e.final.word d _ _ e.rows
    (fsbSourceGenerated_nonempty p e) q o hq ho fuel T t port ins x y shift rst H tyShift
    hsw hshift hv ht hp hcut

/-- The actual complete source-generated child yields the bit-exact local
butterfly at the physical frame clock, with no numerical initializer premise.
Successful callback shape/execution, source domain and washout remain explicit. -/
theorem fftStageNSyncBramSourceGenerated_frame (p : FftStageNP)
    (e : FftStageNBramSourceExecution p) (d : FftStageNSyncBramInitDomain p e.final.word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t0 index port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ)
    (H : FftStageNSyncPrefix p ins T x y (syncImpulse t0)) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage≤tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : biplexMixedFrameStart p t0+index+fsnSyncLatency p≤T) (hp : port<2)
    (hc : fsbInitSourceCutoff p≤biplexMixedFrameStart p t0+index+fsnSyncLatency p) :
    ((Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceGenerated p e)).clean) ins T)[port]?.bind
      (·[biplexMixedFrameStart p t0+index+fsnSyncLatency p]?)).getD none=
    some (biplexLocalNow p q o index (biplexLocalShift p shift (biplexMixedFrameStart p t0+index))
      (biplexLocalPairA p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index)
      (biplexLocalPairB p (fun i r => if r=0 then x (t0+1+i) else y (t0+1+i)) index) port) := by
  rw [fftStageNSyncBramSourceGenerated_eq]
  exact fftStageNSyncBramSourceBound_sem_frame p e.final.word d _ _ e.rows
    (fsbSourceGenerated_nonempty p e) q o hq ho fuel T t0 index port ins x y shift H tyShift
    hsw hshift hv ht hp hc

end Casper.Blocks
