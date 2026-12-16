/- Actual first splitter of the explicitly resolved eight-point table twiddle. -/
import CasperLean.FFT.FftBiplexEightResolvedTwiddleInputs
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
local notation "P" => fftBiplexEightResolvedTwiddleP
local notation "C" => fftBiplexEightResolvedTwiddleContext

theorem fftBiplexEightResolvedFrame_fields
    (ins : Array TGStream) (T t L : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    Casper.field [36,37] (delayed L 0 (fftBiplexEightResolvedFrame a b rst) t) 0=
      delayed L 0 (fun s => (b s).bits) t ∧
    Casper.field [36,37] (delayed L 0 (fftBiplexEightResolvedFrame a b rst) t) 1=
      delayed L 0 (fftBiplexEightResolvedSide a rst) t := by
  by_cases hl : L≤t
  · have hu : t-L≤T := by omega
    have h := tgFrameBits_field P (b (t-L)).bits (syncTV (rst (t-L))).bits (a (t-L)).bits 0
      (H.bFit _ hu) (H.sFit _ hu) (H.aFit _ hu) (H.eFit _ hu)
    rw [show tgDataWidth P=36 from rfl, show (tgSideWidths P).sum=37 from rfl] at h
    simpa only [delayed,hl,ite_true,fftBiplexEightResolvedFrame,fftBiplexEightResolvedSide] using h
  · simp [delayed,hl,Casper.field]

theorem fftBiplexEightResolvedTwiddle_expand
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    (tgAt (tgExpand C ins T) T 0)[t]?.getD none =
      some ⟨{w:=36},delayed (tgTableCoeffLatency P) 0 (fun s => (b s).bits) t⟩ ∧
    (tgAt (tgExpand C ins T) T 1)[t]?.getD none =
      some ⟨{w:=37},delayed (tgTableCoeffLatency P) 0 (fftBiplexEightResolvedSide a rst) t⟩ := by
  let frame := delayed (tgTableCoeffLatency P) 0 (fftBiplexEightResolvedFrame a b rst) t
  have hx : (#[tgAt (tgCoeff C ins T) T 1][0]?.bind (·[t]?)).getD none=
      some ⟨{w:=73},frame⟩ := fftBiplexEightResolvedTwiddle_misc ins T t a b rst ht H
  have hf := fftBiplexEightResolvedFrame_fields ins T t (tgTableCoeffLatency P) a b rst ht H
  constructor
  · rw [tgExpand_sample C ins T 0 t (by omega)]
    change ((Netlist.sem 64 (busExpand (tgExpandParams P)) _ T)[0]?.bind (·[t]?)).getD none = _
    rw [tgExpandParams_eq]
    have h := busExpand_sem_value (tgExpandLanes P) (by simp [tgExpandLanes])
      (tgExpandLanes_valid P (by decide) (by decide)) 0 64 T t
      (by simp [tgExpandLanes]) ht _ ⟨{w:=73},frame⟩ rfl hx
    change _ = some (TV.mk {w:=36} (Casper.field [36,37] frame 0)) at h
    exact h.trans (congrArg (fun x => some (TV.mk {w:=36} x)) hf.1)
  · rw [tgExpand_sample C ins T 1 t (by omega)]
    change ((Netlist.sem 64 (busExpand (tgExpandParams P)) _ T)[1]?.bind (·[t]?)).getD none = _
    rw [tgExpandParams_eq]
    have h := busExpand_sem_value (tgExpandLanes P) (by simp [tgExpandLanes])
      (tgExpandLanes_valid P (by decide) (by decide)) 1 64 T t
      (by simp [tgExpandLanes]) ht _ ⟨{w:=73},frame⟩ rfl hx
    change _ = some (TV.mk {w:=37} (Casper.field [36,37] frame 1)) at h
    exact h.trans (congrArg (fun x => some (TV.mk {w:=37} x)) hf.2)
end Casper.FFT
