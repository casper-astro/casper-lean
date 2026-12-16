/- Actual final splitter, data and Boolean control ports of the declared twiddle. -/
import CasperLean.FFT.FftBiplexEightResolvedTwiddleValues
import CasperLean.Blocks.TwiddleGeneralTableControls
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
local notation "P" => fftBiplexEightResolvedTwiddleP
local notation "C" => fftBiplexEightResolvedTwiddleContext

theorem fftBiplexEightResolvedSide_fields
    (ins : Array TGStream) (T t L : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    Casper.field [1,36] (delayed L 0 (fftBiplexEightResolvedSide a rst) t) 0=
      delayed L 0 (fun s => (syncTV (rst s)).bits) t ∧
    Casper.field [1,36] (delayed L 0 (fftBiplexEightResolvedSide a rst) t) 1=
      delayed L 0 (fun s => (a s).bits) t := by
  by_cases hl : L≤t
  · have hu : t-L≤T := by omega
    have h := tgSideBits_fields P (syncTV (rst (t-L))).bits (a (t-L)).bits 0
      (H.sFit _ hu) (H.aFit _ hu) (H.eFit _ hu)
    change Casper.field [1,36] _ 0=_ ∧ Casper.field [1,36] _ 1=_ ∧ _ at h
    simpa only [delayed,hl,ite_true,fftBiplexEightResolvedSide] using And.intro h.1 h.2.1
  · simp [delayed,hl,Casper.field]

theorem fftBiplexEightResolvedTwiddle_expand1
    (ins : Array TGStream) (T t r : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (hr : r<2) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    (tgAt (tgExpand1 C ins T) T r)[t]?.getD none=
      some ⟨(busExpandMixedLane (tgExpand1Lanes P) r).ty,
        Casper.field [1,36] (delayed (tgTableLatency P) 0
          (fftBiplexEightResolvedSide a rst) t) r⟩ := by
  rw [tgExpand1_sample C ins T r t hr]
  change ((Netlist.sem 64 (busExpand (tgExpand1Params P)) #[tgAt (tgConvert C ins T) T 1] T)[r]?.bind (·[t]?)).getD none = _
  rw [tgExpand1Params_eq]
  have hr' : r < (tgExpand1Lanes P).length := hr
  have hk : (busExpandMixedLane (tgExpand1Lanes P) r).kind.kept=true := by
    interval_cases r <;> rfl
  have hp : busExpandMixedPort (tgExpand1Lanes P) r-1=r := by
    interval_cases r <;> rfl
  have hx : (#[tgAt (tgConvert C ins T) T 1][0]?.bind (·[t]?)).getD none=
      some ⟨{w:=37},delayed (tgTableLatency P) 0 (fftBiplexEightResolvedSide a rst) t⟩ :=
    fftBiplexEightResolvedTwiddle_convert_misc ins T t a b rst ht H
  have h := busExpandMixed_sem_value (tgExpand1Lanes P)
    (tgExpand1Lanes_valid P (by decide) (by decide)) r hr' hk 64 T t ht _
    ⟨{w:=37},delayed (tgTableLatency P) 0 (fftBiplexEightResolvedSide a rst) t⟩ rfl hx
  simpa only [hp,show busExpandMixedWidths (tgExpand1Lanes P)=[1,36] from rfl] using h

theorem fftBiplexEightResolvedTwiddle_run_data
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    ((fftBiplexEightResolvedTwiddle.run ins T)[1]?.bind (·[t]?)).getD none =
      some (fftBiplexEightResolvedTwiddleOutput b rst t) := by
  rw [fftBiplexEightResolvedTwiddle_run]
  exact fftBiplexEightResolvedTwiddle_convert ins T t a b rst ht H

theorem fftBiplexEightResolvedTwiddle_run_controls
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    ((fftBiplexEightResolvedTwiddle.run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=36},delayed (tgTableLatency P) 0 (fun s => (a s).bits) t⟩ ∧
    ((fftBiplexEightResolvedTwiddle.run ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency P) 0 (fun s => (syncTV (rst s)).bits) t⟩ := by
  rw [fftBiplexEightResolvedTwiddle_run]
  have hf := fftBiplexEightResolvedSide_fields ins T t (tgTableLatency P) a b rst ht H
  have h0 := fftBiplexEightResolvedTwiddle_expand1 ins T t 0 a b rst ht (by omega) H
  have h1 := fftBiplexEightResolvedTwiddle_expand1 ins T t 1 a b rst ht (by omega) H
  constructor
  · change _ = some (TV.mk {w:=36} (Casper.field [1,36] _ 1)) at h1
    exact h1.trans (congrArg (fun n => some (TV.mk {w:=36} n)) hf.2)
  · change _ = some (TV.mk {w:=1,bool:=true} (Casper.field [1,36] _ 0)) at h0
    exact h0.trans (congrArg (fun n => some (TV.mk {w:=1,bool:=true} n)) hf.1)
end Casper.FFT
