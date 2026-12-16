/- Closed, all-cycle machine commutator under one isolated reset.
The reference retains the pre-reset free-running phase, register fill, all
source masks and the raw bypass. It contains no netlist or state recursion. -/
import CasperLean.FFT.BiplexSource

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Actual selector, including cycles on and before the delayed reset. -/
def fsdFrameMachineSelect (p : FftStageNP) (t0 t : ℕ) : ℕ :=
  ((if t≤t0+fftStageNFanLatency p then t else t-(t0+fftStageNFanLatency p+1))%
    (2*fftStageNDepth p))/fftStageNDepth p%2

def fsdFrameMachineFront (p : FftStageNP) (x : ℕ → ℕ) (t : ℕ) : ℕ :=
  if fftStageNFanLatency p≤t then x (t-fftStageNFanLatency p) else 0

def fsdFrameMachineBack (p : FftStageNP) (y : ℕ → ℕ) (t : ℕ) : ℕ :=
  if fftStageNDepth p+fftStageNFanLatency p≤t
  then y (t-(fftStageNDepth p+fftStageNFanLatency p))%2^(fsdPackedWidth p) else 0

def fsdFrameMachineChoice (p : FftStageNP) (t0 : ℕ) (swap : Bool)
    (x y : ℕ → ℕ) (t : ℕ) : ℕ :=
  if fsdFrameMachineSelect p t0 t=0
  then if swap then fsdFrameMachineBack p y t else fsdFrameMachineFront p x t
  else if swap then fsdFrameMachineFront p x t else fsdFrameMachineBack p y t

/-- Fully indexed A path: both register fill and the last packed-word mask. -/
def fsdFrameMachineA (p : FftStageNP) (t0 : ℕ) (x y : ℕ → ℕ) (t : ℕ) : ℕ :=
  let L := fftStageNDepth p+fftStageNFanLatency p+fftStageNMuxLatency p
  if L≤t then fsdFrameMachineChoice p t0 false x y (t-L)%2^(fsdPackedWidth p) else 0

/-- Fully indexed B path: the source-A branch intentionally remains raw. -/
def fsdFrameMachineB (p : FftStageNP) (t0 : ℕ) (x y : ℕ → ℕ) (t : ℕ) : ℕ :=
  let L := fftStageNFanLatency p+fftStageNMuxLatency p
  if L≤t then fsdFrameMachineChoice p t0 true x y (t-L) else 0

private theorem mask_delay (L w : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    delayed L 0 (fun s => x s%2^w) t=delayed L 0 x t%2^w := by
  by_cases h : L≤t <;> simp [delayed,h]

/-- The reference selector is the actual resettable counter's MSB. -/
theorem fsdFrameMachineSelect_eq (p : FftStageNP) (t0 t : ℕ) :
    fsdSelect p (syncImpulse t0) t=fsdFrameMachineSelect p t0 t := by
  unfold fsdSelect
  rw [fsdPhase_impulse]
  rfl

/-- Combining the first delay preserves its source mask and every fill cycle. -/
theorem fsdFrameMachineBack_eq (p : FftStageNP) (y : ℕ → ℕ) (t : ℕ) :
    fsdFirstDelay p y t=fsdFrameMachineBack p y t := by
  unfold fsdFirstDelay fsdFront
  rw [mask_delay,delayed_delayed]
  by_cases h : fftStageNDepth p+fftStageNFanLatency p≤t <;>
    simp [fsdFrameMachineBack,delayed,h]

private theorem choice_eq (p : FftStageNP) (t0 : ℕ) (swap : Bool) (x y : ℕ → ℕ) :
    (fun s => if fsdSelect p (syncImpulse t0) s=0
      then if swap then fsdFirstDelay p y s else fsdFront p x s
      else if swap then fsdFront p x s else fsdFirstDelay p y s)=
      fsdFrameMachineChoice p t0 swap x y := by
  funext s
  simp only [fsdFrameMachineChoice,fsdFrameMachineSelect_eq,fsdFrameMachineBack_eq]
  rfl

/-- Exact all-cycle equality to the actual proved distributed A path. -/
theorem fsdFrameMachineA_eq (p : FftStageNP) (t0 : ℕ) (x y : ℕ → ℕ) :
    fsdDataA p x y (syncImpulse t0)=fsdFrameMachineA p t0 x y := by
  funext t
  unfold fsdDataA fsdMuxBits
  rw [mask_delay,choice_eq,delayed_delayed,delayed_delayed]
  simp only [fsdFrameMachineA,delayed]
  split_ifs <;> simp

/-- Exact all-cycle equality to the actual proved distributed B path. -/
theorem fsdFrameMachineB_eq (p : FftStageNP) (t0 : ℕ) (x y : ℕ → ℕ) :
    fsdDataB p x y (syncImpulse t0)=fsdFrameMachineB p t0 x y := by
  funext t
  unfold fsdDataB fsdMuxBits
  rw [choice_eq,delayed_delayed]
  rfl

/-- Past the first complete window, the all-cycle reference is precisely the
source's time/lane permutation, with the packed mask retained. -/
theorem fsdFrameMachineA_index (p : FftStageNP) (t0 k : ℕ) (x y : ℕ → ℕ) :
    fsdFrameMachineA p t0 x y (fsdFrameStart p t0+k)=
      (if (Casper.FFT.biplexSwap (fftStageNDepth p) k 0).2=0
      then x (t0+1+(Casper.FFT.biplexSwap (fftStageNDepth p) k 0).1)
      else y (t0+1+(Casper.FFT.biplexSwap (fftStageNDepth p) k 0).1))%2^(fsdPackedWidth p) := by
  rw [←fsdFrameMachineA_eq]
  exact Casper.FFT.biplexSource_commutator_A p t0 k x y

/-- B retains the raw A-bypass detail at the same indexed source pairs. -/
theorem fsdFrameMachineB_index (p : FftStageNP) (t0 k : ℕ) (x y : ℕ → ℕ) :
    fsdFrameMachineB p t0 x y (fsdFrameStart p t0+k)=
      if (Casper.FFT.biplexSwap (fftStageNDepth p) k 1).2=0
      then x (t0+1+(Casper.FFT.biplexSwap (fftStageNDepth p) k 1).1)
      else y (t0+1+(Casper.FFT.biplexSwap (fftStageNDepth p) k 1).1)%2^(fsdPackedWidth p) := by
  rw [←fsdFrameMachineB_eq]
  exact Casper.FFT.biplexSource_commutator_B p t0 k x y

end Casper.Blocks
