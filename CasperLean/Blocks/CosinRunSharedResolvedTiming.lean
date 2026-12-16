/- Settled lookup and startup for the resolved circuit's actual pipeline. -/
import CasperLean.Blocks.CosinRunSharedResolvedValues
import CasperLean.Blocks.CosinRunSharedTiming

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem cosinRunSharedResolvedData_after (p : CosinP) (words : Array ℕ)
    (q : Bool) (theta : ℕ → ℕ) (t : ℕ) (ht : cosinLatency p≤t) :
    cosinRunSharedResolvedData p words q theta t =
      cosinRunSharedResolvedLookup p words q (theta (t-cosinLatency p)) := by
  have hpost : p.negLatency+p.muxLatency≤t := by unfold cosinLatency at ht; omega
  have hbr : p.bramLatency≤t-(p.negLatency+p.muxLatency) := by
    unfold cosinLatency at ht; omega
  have haddr : cosinRunAddressLatency p≤t-(p.negLatency+p.muxLatency)-p.bramLatency := by
    unfold cosinLatency at ht; unfold cosinRunAddressLatency; omega
  have hflag : cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by
    unfold cosinLatency at ht; unfold cosinRunAddressLatency; omega
  have htime : t-(p.negLatency+p.muxLatency)-p.bramLatency-cosinRunAddressLatency p=
      t-cosinLatency p := by
    unfold cosinRunAddressLatency cosinLatency; omega
  have htime' : t-(p.negLatency+p.muxLatency)-(cosinRunAddressLatency p+p.bramLatency)=
      t-cosinLatency p := by
    unfold cosinRunAddressLatency cosinLatency; omega
  simp [cosinRunSharedResolvedData,delayed,hpost,cosinRunInvertSelected,
    cosinRunSharedFlagTrace,hflag,htime',cosinRunSharedResolvedWordTrace,hbr,
    cosinRunSharedAddressTrace,haddr,htime,cosinRunInvertNegBits,
    cosinRunSharedResolvedLookup]

theorem cosinRunSharedResolvedData_startup (p : CosinP) (words : Array ℕ)
    (q : Bool) (theta : ℕ → ℕ) (t : ℕ)
    (ht : t<p.bramLatency+p.negLatency+p.muxLatency) :
    cosinRunSharedResolvedData p words q theta t=0 := by
  by_cases hp : p.negLatency+p.muxLatency≤t
  · have hb : ¬p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    have hf : ¬cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    simp [cosinRunSharedResolvedData,cosinRunInvertSelected,cosinRunSharedFlagTrace,
      cosinRunSharedResolvedWordTrace,delayed,hp,hb,hf]
  · simp [cosinRunSharedResolvedData,delayed,hp]

theorem cosinRunSharedResolvedData_entry_zero (p : CosinP) (words : Array ℕ)
    (q : Bool) (theta : ℕ → ℕ) (t : ℕ)
    (hlo : p.bramLatency+p.negLatency+p.muxLatency≤t) (hhi : t<cosinLatency p) :
    cosinRunSharedResolvedData p words q theta t=
      cosinRunSharedResolvedWord words 0 := by
  have hp : p.negLatency+p.muxLatency≤t := by omega
  have hb : p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
  have ha : ¬cosinRunAddressLatency p≤t-(p.negLatency+p.muxLatency)-p.bramLatency := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  have hf : ¬cosinRunAddressLatency p+p.bramLatency≤t-(p.negLatency+p.muxLatency) := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  simp [cosinRunSharedResolvedData,cosinRunInvertSelected,cosinRunSharedFlagTrace,
    cosinRunSharedResolvedWordTrace,cosinRunSharedAddressTrace,delayed,hp,hb,ha,hf]

end Casper.Blocks
