/- Actual resolved butterfly data and control ports, before frame retiming. -/
import CasperLean.FFT.FftBiplexEightResolvedTwiddleControls
import CasperLean.Blocks.ButterflyGeneralTableResetInputs
import CasperLean.Blocks.ButterflyStaticShiftOutputs
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
local notation "P" => fftBiplexEightResolvedTwiddleP
local notation "B" => fftBiplexEightResolvedButterflyP
local notation "S" => (fun ins T => fftBiplexEightResolvedTwiddle.run ins T)

def fftBiplexEightResolvedButterflyData (a b : ℕ → TV) (rst : ℕ → Bool) (t port : ℕ) : ℕ :=
  Casper.field [36,36]
    (butterflyStaticShiftData B .roundInf .saturate
      (delayed (tgTableLatency P) 0 (fun s => (a s).bits))
      (fun s => (fftBiplexEightResolvedTwiddleOutput b rst s).bits) t).bits port

theorem fftBiplexEightResolvedTwiddleOutput_ty (b : ℕ → TV) (rst : ℕ → Bool) (t : ℕ) :
    (fftBiplexEightResolvedTwiddleOutput b rst t).ty={w:=38} := by
  have hw : (fftBiplexEightResolvedTwiddleOutput b rst t).ty.w=38 := by
    unfold fftBiplexEightResolvedTwiddleOutput
    rw [busConvertOutput_width,busConvertUniform_output_widths]
    rfl
  have he : (fftBiplexEightResolvedTwiddleOutput b rst t).ty=
      {w:=(fftBiplexEightResolvedTwiddleOutput b rst t).ty.w} := rfl
  rw [he,hw]

theorem fftBiplexEightResolvedButterfly_prefix
    (ins : Array TGStream) (T : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    ButterflyTwiddlePrefix B BusConvertQuant.roundInf.code
      (butterflyStaticShiftLane B .roundInf .saturate).overflowCode S ins T
      {w:=36} {w:=38} (delayed (tgTableLatency P) 0 (fun s => (a s).bits))
      (fun s => (fftBiplexEightResolvedTwiddleOutput b rst s).bits) := by
  have HI := butterflyGeneralStatic_input_prefix B (by decide) ins T a b _ _ H
  refine ⟨rfl,rfl,?_,?_⟩
  · intro u hu
    rw [butterflyRunTwiddle_sample B _ _ S ins T 0 u (by omega)]
    exact (fftBiplexEightResolvedTwiddle_run_controls (butterflyTwiddleInputs ins T) T u a b rst hu HI).1
  · intro u hu
    rw [butterflyRunTwiddle_sample B _ _ S ins T 1 u (by omega)]
    have h := fftBiplexEightResolvedTwiddle_run_data (butterflyTwiddleInputs ins T) T u a b rst hu HI
    have he : fftBiplexEightResolvedTwiddleOutput b rst u=
        ⟨{w:=38},(fftBiplexEightResolvedTwiddleOutput b rst u).bits⟩ := by
      have hty := fftBiplexEightResolvedTwiddleOutput_ty b rst u
      cases hv : fftBiplexEightResolvedTwiddleOutput b rst u with
      | mk ty bits => simp only [hv] at hty; cases hty; rfl
    rw [he] at h
    exact h

theorem fftBiplexEightResolvedButterfly_data
    (ins : Array TGStream) (T t port : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (hp : port<2) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    ((fftBiplexEightResolvedButterfly.run ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=36},fftBiplexEightResolvedButterflyData a b rst t port⟩ := by
  change (((butterflyRaw B BusConvertQuant.roundInf.code
    (butterflyStaticShiftLane B .roundInf .saturate).overflowCode S).run ins T)[port]?.bind (·[t]?)).getD none=_
  rw [butterflyRaw_run]
  exact butterflyStaticShiftStreams_data_value B (by decide) (by decide) (by decide) (by decide)
    (by decide) .roundInf .saturate S ins T t port {w:=36} {w:=38} _ _
    (fftBiplexEightResolvedButterfly_prefix ins T a b rst H) ht hp

theorem fftBiplexEightResolvedButterfly_sync
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftBiplexEightResolvedTwiddlePrefix ins T a b rst) :
    ((fftBiplexEightResolvedButterfly.run ins T)[3]?.bind (·[t]?)).getD none=
      some (syncTV (delayed (tgTableLatency P+butterflySyncLatency B) false rst t)) := by
  have HI := butterflyGeneralStatic_input_prefix B (by decide) ins T a b _ _ H
  have hx : ∀ s≤T, ((butterflyRunTwiddle B BusConvertQuant.roundInf.code
      (twiddleGeneralOverflowValue .saturate) S ins T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency P) 0 (fun u => (syncTV (rst u)).bits) s⟩ := by
    intro s hs
    rw [butterflyRunTwiddle_sample B _ _ S ins T 2 s (by omega)]
    exact (fftBiplexEightResolvedTwiddle_run_controls (butterflyTwiddleInputs ins T) T s a b rst hs HI).2
  change (((butterflyRaw B BusConvertQuant.roundInf.code
    (twiddleGeneralOverflowValue .saturate) S).run ins T)[3]?.bind (·[t]?)).getD none=_
  rw [butterflyRaw_run,butterflyRunStreams_sync_value B _ _ S ins T t ht _ _ hx]
  rw [delayed_delayed,Nat.add_comm (butterflySyncLatency B)]
  by_cases hl : tgTableLatency P+butterflySyncLatency B≤t <;> simp [syncTV,delayed,hl]
end Casper.FFT
