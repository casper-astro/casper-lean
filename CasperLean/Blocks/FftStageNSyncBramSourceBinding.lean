/- Bind a successful symbolic source RAM suffix into the real BRAM-stage
context. The original fftStageN initializer is unchanged. Full MATLAB numerical
translation/layout success is not inferred from this conditional binding. -/
import CasperLean.Blocks.BusSinglePortRamSourceSuffix
import CasperLean.Blocks.FftStageNSyncBramInitFrame

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Initial words are the structured columns of the supplied successful source
translation; they are not arbitrary child semantics or a replacement zero vector. -/
def fsbSourceInit (p : FftStageNP) (word : ℕ) (out : BusSpramTranslationOutput)
    (hc : out.columns=busSpramZeroCount (fftStageNBramParams p) word) : ℕ → Ty → List ℕ :=
  busSpramResolvedInit (busSpramSuffixParams (fftStageNBramParams p) out) word
    (busSpramSuffixImage (fftStageNBramParams p) word out hc)

/-- Actual child-generator suffix semantics in the existing stage binder. -/
def fftStageNSyncBramSourceBound (p : FftStageNP) (word : ℕ)
    (out : BusSpramTranslationOutput)
    (hc : out.columns=busSpramZeroCount (fftStageNBramParams p) word) :
    FftStageNSyncBramContext :=
  {p:=p,
    ram:=Netlist.sem 64 (busSpramSourceSuffix (fftStageNBramParams p) word out hc),
    sync:=Netlist.sem 64 (syncDelay "sync_delay" (fftStageNDepth p)),
    butterfly:=Netlist.sem 64 (butterfly (fftStageNButterfly p))}

/-- Actual source row count supplies the requested RAM depth. -/
theorem fsbSourceSuffix_params (p : FftStageNP) (out : BusSpramTranslationOutput)
    (hr : out.rows=fftStageNDepth p) :
    busSpramSuffixParams (fftStageNBramParams p) out=fftStageNBramParams p := by
  simp [busSpramSuffixParams,fftStageNBramParams,hr]

/-- Successful source suffix yields the exact initialized child, with its
column payload intact. Only dimension/layout facts are required. -/
theorem fsbSourceSuffix_generate (p : FftStageNP) (word : ℕ)
    (out : BusSpramTranslationOutput)
    (hc : out.columns=busSpramZeroCount (fftStageNBramParams p) word)
    (hr : out.rows=fftStageNDepth p) (hn : 0<out.columns) :
    busSpramSourceSuffix (fftStageNBramParams p) word out hc =
      .ok (busSpramInitRaw (fftStageNBramParams p) word (fsbSourceInit p word out hc)) := by
  rw [busSpramSourceSuffix_generate _ _ _ hc hn]
  exact congrArg Except.ok (congrArg
    (fun rp => busSpramInitRaw rp word (fsbSourceInit p word out hc))
    (fsbSourceSuffix_params p out hr))

/-- Connect the source-payload binder to the independently proved alternate
initialized-stage execution, rather than assuming its RAM semantics. -/
theorem fftStageNSyncBramSourceBound_eq (p : FftStageNP) (word : ℕ)
    (out : BusSpramTranslationOutput)
    (hc : out.columns=busSpramZeroCount (fftStageNBramParams p) word)
    (hr : out.rows=fftStageNDepth p) (hn : 0<out.columns) :
    fftStageNSyncBramSourceBound p word out hc =
      fftStageNSyncBramInitialized p word (fsbSourceInit p word out hc) := by
  have hcount : 0<busSpramZeroCount (fftStageNBramParams p) word := by omega
  simp only [fftStageNSyncBramSourceBound,fftStageNSyncBramInitialized,
    fsbSourceSuffix_generate p word out hc hr hn,busSpramInitRaw_clean _ _ _ hcount]

/-- Original stage nodes, wires and masks, with this exact source suffix bound
at the RAM child. No equality to the frozen zero-only initializer is asserted. -/
theorem fftStageNSyncBramSourceBound_raw (p : FftStageNP) (word : ℕ)
    (out : BusSpramTranslationOutput)
    (hc : out.columns=busSpramZeroCount (fftStageNBramParams p) word)
    (ha : p.async=false) (hb : fftStageNUsesBram p=true) (delay : FftStageSem) :
    fftStageNRaw p delay (fftStageNSyncBramSourceBound p word out hc).ram
      (fftStageNSyncBramSourceBound p word out hc).sync
      (fftStageNSyncBramSourceBound p word out hc).butterfly =
      fsbRaw (fftStageNSyncBramSourceBound p word out hc) :=
  fftStageNRaw_sync_bram (fftStageNSyncBramSourceBound p word out hc) ha hb delay

/-- Real stage scheduler for the bound source suffix, preserving arbitrary
optional traces. This transports directly to the late-frame washout theorems. -/
theorem fftStageNSyncBramSourceBound_sem (p : FftStageNP) (word : ℕ)
    (out : BusSpramTranslationOutput)
    (hc : out.columns=busSpramZeroCount (fftStageNBramParams p) word)
    (hr : out.rows=fftStageNDepth p) (hn : 0<out.columns)
    (fuel : ℕ) (ins : Array FSBStream) (T : ℕ) :
    Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceBound p word out hc)).clean) ins T =
      fftStageNSyncBramStreams
        (fftStageNSyncBramInitialized p word (fsbSourceInit p word out hc)) ins T := by
  rw [fftStageNSyncBramSourceBound_eq p word out hc hr hn,fsbRaw_clean]
  exact fsbRaw_run _ ins T

end Casper.Blocks
