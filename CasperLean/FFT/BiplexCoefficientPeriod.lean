/- Exact address facts for the source-generated coefficient ROM. The numerical
contents remain the Float-generated values of the real source initializer. -/
import CasperLean.FFT.BiplexComplexTable

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Every source table word repeats after one complete coefficient-address
cycle. This holds across shared RAM, packed ROM, and quarter RAM branches. -/
theorem biplexTableFrameCoefficient_period (p : TwiddleP) (stage index : ℕ) :
    biplexTableFrameCoefficient p stage
        (index + 2 ^ (p.FFTSize - stage) * 2 ^ (stage - 1)) =
      biplexTableFrameCoefficient p stage index := by
  unfold biplexTableFrameCoefficient
  rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ (p.FFTSize - stage))]
  rw [Nat.add_mod_right]

/-- The decoded complex coefficient inherits the exact source-address period. -/
theorem biplexStoredCoefficient_period (p : TwiddleP) (stage index : ℕ) :
    biplexStoredCoefficient p stage
        (index + 2 ^ (p.FFTSize - stage) * 2 ^ (stage - 1)) =
      biplexStoredCoefficient p stage index := by
  simp only [biplexStoredCoefficient, biplexTableFrameCoefficient_period]

/-- For a valid generated stage, the coefficient address has half-frame
period in physical sample indices. -/
theorem biplexTableFrameCoefficient_halfFrame (p : TwiddleP) (stage index : ℕ)
    (hstage : 1 ≤ stage) (hsize : stage ≤ p.FFTSize) :
    biplexTableFrameCoefficient p stage (index + 2 ^ (p.FFTSize - 1)) =
      biplexTableFrameCoefficient p stage index := by
  have he : p.FFTSize - stage + (stage - 1) = p.FFTSize - 1 := by omega
  have hp := biplexTableFrameCoefficient_period p stage index
  rw [← pow_add, he] at hp
  exact hp

/-- The decoded physical coefficient has the same half-frame period. -/
theorem biplexStoredCoefficient_halfFrame (p : TwiddleP) (stage index : ℕ)
    (hstage : 1 ≤ stage) (hsize : stage ≤ p.FFTSize) :
    biplexStoredCoefficient p stage (index + 2 ^ (p.FFTSize - 1)) =
      biplexStoredCoefficient p stage index := by
  simp only [biplexStoredCoefficient,
    biplexTableFrameCoefficient_halfFrame p stage index hstage hsize]

/-- The coefficient expression retains its period after assembling the core's
butterfly and twiddle parameters. Its physical table interpretation applies to
table stages (stage at least three); earlier stages use pass/rotation paths. -/
theorem biplexStageStoredCoefficient_halfFrame (p : BiplexCoreP) (k index : ℕ)
    (hk : k + 1 ≤ p.FFTSize) :
    biplexStageStoredCoefficient p k (index + 2 ^ (p.FFTSize - 1)) =
      biplexStageStoredCoefficient p k index := by
  let sp := biplexCoreStageParams p (k + 1)
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  have htp : tp.FFTSize = p.FFTSize := rfl
  have hsp : sp.FFTStage = k + 1 := rfl
  have h := biplexStoredCoefficient_halfFrame tp sp.FFTStage index
    (by rw [hsp]; omega) (by rw [hsp, htp]; exact hk)
  simpa only [biplexStageStoredCoefficient, htp] using h

/-- The reference stage root uses the same address period as the physical
coefficient. This statement concerns only indexing, not numeric ROM accuracy. -/
theorem biplexStageRoot_halfFrame (p : BiplexCoreP) (ω : ℂ) (k index : ℕ)
    (hk : k + 1 ≤ p.FFTSize) :
    biplexStageRoot p ω k (index + 2 ^ (p.FFTSize - 1)) =
      biplexStageRoot p ω k index := by
  have he : p.FFTSize - (k + 1) + k = p.FFTSize - 1 := by omega
  have hper : biplexStageRoot p ω k
      (index + 2 ^ (p.FFTSize - (k + 1)) * 2 ^ k) =
      biplexStageRoot p ω k index := by
    unfold biplexStageRoot
    dsimp only
    rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ (p.FFTSize - (k + 1)))]
    rw [Nat.add_mod_right]
  rw [← pow_add, he] at hper
  exact hper

/-- Stored-coefficient discrepancy can be checked on one half-frame: every
later half-frame has the identical actual source word and ideal stage root. -/
theorem biplexStageCoefficientDiscrepancy_halfFrame
    (p : BiplexCoreP) (ω : ℂ) (k index : ℕ) (hk : k + 1 ≤ p.FFTSize) :
    biplexStageStoredCoefficient p k (index + 2 ^ (p.FFTSize - 1)) -
        biplexStageRoot p ω k (index + 2 ^ (p.FFTSize - 1)) =
      biplexStageStoredCoefficient p k index - biplexStageRoot p ω k index := by
  rw [biplexStageStoredCoefficient_halfFrame p k index hk,
    biplexStageRoot_halfFrame p ω k index hk]

/-- During the first butterfly block, the coefficient address is zero. The
coefficient itself is still the generated word, including Float quantization. -/
private theorem reverseBits_zero (n : ℕ) : reverseBits n 0 = 0 := by
  unfold reverseBits
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

theorem biplexTableFrameCoefficient_firstBlock (p : TwiddleP) (stage index : ℕ)
    (hindex : index < 2 ^ (p.FFTSize - stage)) :
    biplexTableFrameCoefficient p stage index =
      coeffGenStageDefaultLookup (twiddleGeneralCoeffParams p) stage 0 := by
  simp [biplexTableFrameCoefficient, Nat.div_eq_of_lt hindex, reverseBits_zero]

/-- The source coefficient is constant across the first butterfly block. -/
theorem biplexStoredCoefficient_firstBlock (p : TwiddleP) (stage index : ℕ)
    (hindex : index < 2 ^ (p.FFTSize - stage)) :
    biplexStoredCoefficient p stage index = biplexStoredCoefficient p stage 0 := by
  simp only [biplexStoredCoefficient,
    biplexTableFrameCoefficient_firstBlock p stage index hindex,
    biplexTableFrameCoefficient_firstBlock p stage 0 (by positivity)]

/-- At FFT size three, the first generated table stage traverses the four
actual source addresses in bit-reversed order `0, 2, 1, 3`. -/
theorem biplexTableFrameCoefficient_stageThree (p : TwiddleP)
    (hsize : p.FFTSize = 3) (index : ℕ) :
    biplexTableFrameCoefficient p 3 index =
      coeffGenStageDefaultLookup (twiddleGeneralCoeffParams p) 3
        (if index % 4 = 0 then 0 else if index % 4 = 1 then 2
          else if index % 4 = 2 then 1 else 3) := by
  have hmod : index % 4 < 4 := Nat.mod_lt _ (by omega)
  have hcases : index % 4 = 0 ∨ index % 4 = 1 ∨
      index % 4 = 2 ∨ index % 4 = 3 := by omega
  have h0 : reverseBits 2 0 = 0 := by decide
  have h1 : reverseBits 2 1 = 2 := by decide
  have h2 : reverseBits 2 2 = 1 := by decide
  have h3 : reverseBits 2 3 = 3 := by decide
  rcases hcases with h | h | h | h <;>
    simp [biplexTableFrameCoefficient, hsize, h, h0, h1, h2, h3]

end Casper.FFT
