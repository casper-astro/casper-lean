import CasperLean.Core.Ports
import CasperLean.Blocks.PfbFir
import CasperLean.Blocks.FftDirectFamilyContract
import CasperLean.Blocks.FftDirectFamilyWitnesses
import CasperLean.Blocks.PowerFamilyOptional
import CasperLean.Blocks.SimpleBramVaccContract

/-! Native end-to-end spectrometer pipeline wired directly from each block's own
`Simulink` namespace (`pfb_fir → fft_direct → bin projection → power → simple_bram_vacc`),
with no separate adapter layer and no external wiring premises. -/
namespace Casper.Simulink.Spectrometer
open Casper.Simulink Casper.Blocks Casper.FftDirectFamily

def pfbConfig : PfbFir.Config :=
  ⟨{ PfbFir.maskDefaults with pfbSize := 3, bitWidthOut := 3, taps := 1 }, by decide⟩

abbrev Coeff := PfbFir.Coefficients pfbConfig

def inWidth : PfbFir.Pol pfbConfig → PfbFir.Lane pfbConfig → Nat := fun _ _ => 16
def source : Ports := PfbFir.Simulink.inputs pfbConfig inWidth

def env : Environment fixedWitness := witnessEnvironment fixedWitness

theorem env_control_zero : ∀ s t, env.controlCompletion s 0 false t = false := by
  intro s t
  rfl

def fftLatency : Nat :=
  FftDirectFamily.Simulink.latency fixedWitness env (stageCount fixedWitness.source - 1)

def pfbLatency : Nat :=
  pfbConfig.mult + pfbConfig.add + PfbFir.Clock.coefficientLatency pfbConfig.bram pfbConfig.fan

def detector : PowerP := ⟨3, 2, 3⟩

/-- Feed PFB output into `fft_direct` with zero shift (static free-running control). -/
def toFft (k : Coeff) :
    SimulinkBlock (PfbFir.Simulink.outputs pfbConfig k)
      (FftDirectFamily.Simulink.inputs fixedWitness) :=
  ⟨fun x t =>
    ⟨sumCase
      (fun i => (x t).data i)
      (sumCase (fun _ => 0) (fun _ => 1)),
     (x t).sync⟩⟩

theorem toFft_sync (k : Coeff) : SyncContract (toFft k) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- Project a single complex frequency bin from `fft_direct`'s output frame. -/
def selectBin (b : Fin 2) :
    SimulinkBlock (FftDirectFamily.Simulink.outputs fixedWitness)
      (PowerFamily.Simulink.inputs detector) :=
  project (FftDirectFamily.Simulink.outputs fixedWitness) (.inl ((0 : Fin 1), b))

theorem selectBin_sync (b : Fin 2) : SyncContract (selectBin b) 0 :=
  project_sync (p := FftDirectFamily.Simulink.outputs fixedWitness) rfl (.inl ((0 : Fin 1), b))

def totalLatency (v : SimpleBramVacc.Config) : Nat :=
  (((pfbLatency + 0) + fftLatency) + 0 + (detector.multLatency + detector.addLatency)) + v.length

/-- Full 5-stage spectrometer built with `Pipeline.next` directly from native block ports. -/
def chain (k : Coeff) (b : Fin 2) (v : SimpleBramVacc.Config) :
    Pipeline source (SimpleBramVacc.Simulink.outputs v) (totalLatency v) :=
  let s0 : Pipeline source (PfbFir.Simulink.outputs pfbConfig k) pfbLatency :=
    ⟨PfbFir.Simulink.block pfbConfig k inWidth, PfbFir.Simulink.sync pfbConfig k inWidth rfl⟩
  let s1 := s0.next (toFft k) (toFft_sync k)
  let s2 := s1.next (FftDirectFamily.Simulink.block fixedWitness env)
    (FftDirectFamily.Simulink.sync fixedWitness env env_control_zero)
  let s3 := s2.next (selectBin b) (selectBin_sync b)
  let s4 := s3.next (PowerFamily.Simulink.block detector) (PowerFamily.Simulink.sync detector)
  s4.next (SimpleBramVacc.Simulink.block (PowerFamily.outputTy detector.bitWidth) v)
    (SimpleBramVacc.Simulink.sync (PowerFamily.outputTy detector.bitWidth) v)

def circuit (k : Coeff) (b : Fin 2) (v : SimpleBramVacc.Config) :
    SimulinkBlock source (SimpleBramVacc.Simulink.outputs v) :=
  (chain k b v).block

theorem sync (k : Coeff) (b : Fin 2) (v : SimpleBramVacc.Config) :
    SyncContract (circuit k b v) (totalLatency v) :=
  (chain k b v).sync

theorem types (k : Coeff) (b : Fin 2) (v : SimpleBramVacc.Config) (x : Stream source) :
    let fir := (PfbFir.Simulink.block pfbConfig k inWidth).run x
    let fft := (FftDirectFamily.Simulink.block fixedWitness env).run ((toFft k).run fir)
    let bin := (selectBin b).run fft
    let mag := (PowerFamily.Simulink.block detector).run bin
    Shape fir ∧ Shape fft ∧ Shape bin ∧ Shape mag ∧ Shape ((circuit k b v).run x) :=
  ⟨typed _ x, typed _ _, typed _ _, typed _ _, typed _ x⟩

/-- End-to-end composition theorem invoking the native `PfbFir`, `FftDirectFamily`,
`PowerFamily`, and `SimpleBramVacc` contracts with zero external wiring hypotheses. -/
theorem spec (k : Coeff) (b : Fin 2) (v : SimpleBramVacc.Config) (x : Stream source) :
    let fir := (PfbFir.Simulink.block pfbConfig k inWidth).run x
    let fftIn := (toFft k).run fir
    (∀ t p lane,
      PfbFir.NumericalContract pfbConfig k inWidth (PfbFir.Simulink.encode pfbConfig inWidth x)
        p lane false t (CasperLean.LastTap.unpack (fir t |>.data (p, lane))).re ∧
      PfbFir.NumericalContract pfbConfig k inWidth (PfbFir.Simulink.encode pfbConfig inWidth x)
        p lane true t (CasperLean.LastTap.unpack (fir t |>.data (p, lane))).im) ∧
    ∃ y, FamilyContract fixedWitness env (FftDirectFamily.Simulink.encode fixedWitness fftIn) y ∧
      (circuit k b v).run x =
        let mag := fun t =>
          PowerFamily.Simulink.frame detector ((selectBin b).run (FftDirectFamily.Simulink.decode fixedWitness ∘ y)) t
            (PowerFamily.optionalSpec detector
              (PowerFamily.inputAt (Bridge.unary ((selectBin b).run (FftDirectFamily.Simulink.decode fixedWitness ∘ y)) t)) t)
        fun t => SimpleBramVacc.Simulink.decode (PowerFamily.outputTy detector.bitWidth) v mag t
          ⟨SimpleBramVacc.specification v
            (SimpleBramVacc.Simulink.samples (PowerFamily.outputTy detector.bitWidth) mag) (pulses mag) t,
           SimpleBramVacc.validSpec v.length (pulses mag) t⟩ := by
  intro fir fftIn
  refine ⟨fun t p lane => (PfbFir.Simulink.spec pfbConfig k inWidth x t).1 p lane, ?_⟩
  obtain ⟨y, hy, hfft⟩ := FftDirectFamily.Simulink.spec fixedWitness env fftIn
  refine ⟨y, hy, ?_⟩
  have htail := series_spec (PowerFamily.Simulink.spec detector)
    (SimpleBramVacc.Simulink.spec (PowerFamily.outputTy detector.bitWidth) v)
  have hrun : (circuit k b v).run x =
      (series (PowerFamily.Simulink.block detector)
        (SimpleBramVacc.Simulink.block (PowerFamily.outputTy detector.bitWidth) v)).run
        ((selectBin b).run ((FftDirectFamily.Simulink.block fixedWitness env).run fftIn)) := rfl
  rw [hrun, hfft]
  exact htail ((selectBin b).run (FftDirectFamily.Simulink.decode fixedWitness ∘ y))

end Casper.Simulink.Spectrometer
