/- Finite-prefix and startup properties of the closed machine commutator. -/
import CasperLean.Blocks.FftStageNSyncDistFrameMachine

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem front_congr (p : FftStageNP) (T t : ℕ) (x x' : ℕ → ℕ)
    (hx : ∀ s≤T, x s=x' s) (ht : t≤T) :
    fsdFrameMachineFront p x t=fsdFrameMachineFront p x' t := by
  unfold fsdFrameMachineFront
  split_ifs
  · exact hx _ (by omega)
  · rfl

private theorem back_congr (p : FftStageNP) (T t : ℕ) (x x' : ℕ → ℕ)
    (hx : ∀ s≤T, x s=x' s) (ht : t≤T) :
    fsdFrameMachineBack p x t=fsdFrameMachineBack p x' t := by
  unfold fsdFrameMachineBack
  split_ifs
  · rw [hx _ (by omega)]
  · rfl

private theorem choice_congr (p : FftStageNP) (t0 T t : ℕ) (swap : Bool)
    (x y x' y' : ℕ → ℕ) (hx : ∀ s≤T, x s=x' s) (hy : ∀ s≤T, y s=y' s) (ht : t≤T) :
    fsdFrameMachineChoice p t0 swap x y t=fsdFrameMachineChoice p t0 swap x' y' t := by
  simp only [fsdFrameMachineChoice,front_congr p T t x x' hx ht,back_congr p T t y y' hy ht]

/-- Equal finite input prefixes suffice for every A sample in that prefix. -/
theorem fsdFrameMachineA_prefix (p : FftStageNP) (t0 T t : ℕ) (x y x' y' : ℕ → ℕ)
    (hx : ∀ s≤T, x s=x' s) (hy : ∀ s≤T, y s=y' s) (ht : t≤T) :
    fsdFrameMachineA p t0 x y t=fsdFrameMachineA p t0 x' y' t := by
  dsimp only [fsdFrameMachineA]
  split_ifs
  · rw [choice_congr p t0 T _ false x y x' y' hx hy (by omega)]
  · rfl

/-- Equal finite input prefixes suffice for every B sample in that prefix. -/
theorem fsdFrameMachineB_prefix (p : FftStageNP) (t0 T t : ℕ) (x y x' y' : ℕ → ℕ)
    (hx : ∀ s≤T, x s=x' s) (hy : ∀ s≤T, y s=y' s) (ht : t≤T) :
    fsdFrameMachineB p t0 x y t=fsdFrameMachineB p t0 x' y' t := by
  dsimp only [fsdFrameMachineB]
  split_ifs
  · exact choice_congr p t0 T _ true x y x' y' hx hy (by omega)
  · rfl

/-- Only the actual A register/delay fill is asserted here, without a frame
alignment assumption or any claim about coefficient-ROM fill. -/
theorem fsdFrameMachineA_startup (p : FftStageNP) (t0 t : ℕ) (x y : ℕ → ℕ)
    (ht : t<fftStageNDepth p+fftStageNFanLatency p+fftStageNMuxLatency p) :
    fsdFrameMachineA p t0 x y t=0 := by
  simp [fsdFrameMachineA,show ¬fftStageNDepth p+fftStageNFanLatency p+fftStageNMuxLatency p≤t by omega]

/-- B's shorter bypass register fill is kept distinct from A's delay fill. -/
theorem fsdFrameMachineB_startup (p : FftStageNP) (t0 t : ℕ) (x y : ℕ → ℕ)
    (ht : t<fftStageNFanLatency p+fftStageNMuxLatency p) :
    fsdFrameMachineB p t0 x y t=0 := by
  simp [fsdFrameMachineB,show ¬fftStageNFanLatency p+fftStageNMuxLatency p≤t by omega]

end Casper.Blocks
