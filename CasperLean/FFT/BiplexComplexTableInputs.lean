/- Decoded coefficient and operand words of the real source table multiplier. -/
import CasperLean.FFT.BiplexComplexLocal

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source-generated settled ROM lookup is fitted in every storage branch. -/
theorem biplexTableLookup_fit (p : CoeffGenP) (stage theta : ℕ) :
    (coeffGenStageDefaultLookup p stage theta).bits<2^(2*p.coeffBitWidth) := by
  have hs (cp : CosinP) (q : Bool) : cosinRunSharedLookup cp q theta<2^cp.nBits := by
    have h := cosinRunSharedData_fitted cp q (fun _=>theta) (cosinLatency cp)
    rw [cosinRunSharedData_after cp q _ _ (by omega)] at h
    exact h
  have hq (cp : CosinP) (q : Bool) : cosinRunQuarterSharedLookup cp q theta<2^cp.nBits := by
    have h := cosinRunQuarterSharedData_fitted cp q (fun _=>theta) (cosinLatency cp)
    rw [cosinRunQuarterSharedData_after cp q _ _ (by omega)] at h
    exact h
  dsimp only [coeffGenStageDefaultLookup]
  by_cases h : stage≤4 ∨ stage=11
  · rw [ite_eq_left h]
    exact Casper.ComplexBits.packed_lt p.coeffBitWidth _ _ (hs _ false) (hs _ true)
  · rw [ite_eq_right h]
    split_ifs
    · exact Casper.ComplexBits.packed_lt p.coeffBitWidth _ _ (toBits_lt _ _) (toBits_lt _ _)
    · exact Casper.ComplexBits.packed_lt p.coeffBitWidth _ _ (hq _ false) (hq _ true)

/-- Generated coefficient fitting is derived from the actual shared/packed/quarter ROM. -/
theorem biplexTableFrameCoefficient_fit (p : TwiddleP) (stage index : ℕ) :
    (biplexTableFrameCoefficient p stage index).bits<2^(2*p.coeffBitWidth) :=
  biplexTableLookup_fit (twiddleGeneralCoeffParams p) stage _

/-- Component decoding equals decoding one packed complex field. -/
theorem biplexPackedComplex_pair (n w : ℕ) (bp : ℤ) (x lane : ℕ) (hl : lane<n) :
    biplexPackedComplex n w bp x lane=
      let pair := field (List.replicate n (2*w)) x lane
      biplexRatComplex (biplexDyadic bp (ofBits true w (pair/2^w)))
        (biplexDyadic bp (ofBits true w (pair%2^w))) := by
  have h0 := biplexField_pair n w x lane 0 hl (by omega)
  have h1 := biplexField_pair n w x lane 1 hl (by omega)
  have hfit : field (List.replicate n (2*w)) x lane<2^(2*w) := by
    have h := field_lt (List.replicate n (2*w)) x lane
    simpa [List.getD,List.getElem?_eq_getElem (by simpa using hl : lane<(List.replicate n (2*w)).length)] using h
  have hdiv : field (List.replicate n (2*w)) x lane/2^w<2^w := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    simpa [show 2*w=w+w by omega,pow_add] using hfit
  change _/2^w%2^w=_ at h0
  rw [Nat.mod_eq_of_lt hdiv,Nat.add_zero] at h0
  have low (a : ℕ) : field [w,w] a 1=a%2^w := by simp [field]
  rw [low] at h1
  unfold biplexPackedComplex biplexComponent
  rw [←h0,←h1]

/-- A fitted source coefficient is unchanged by the actual n-copy replication. -/
theorem biplexPackedComplex_replicated (n w x lane : ℕ) (bp : ℤ)
    (hx : x<2^(2*w)) (hl : lane<n) :
    biplexPackedComplex n w bp (replicatedBits n (2*w) x) lane=
      biplexPackedComplex 1 w bp x 0 := by
  rw [biplexPackedComplex_pair n w bp _ lane hl,biplexPackedComplex_pair 1 w bp x 0 (by omega)]
  rw [replicatedBits_field n (2*w) x lane hx hl]
  simp [field,Nat.mod_eq_of_lt hx]

/-- Exact decoded ROM coefficient (not an ideal root of unity). -/
def biplexStoredCoefficient (p : TwiddleP) (stage index : ℕ) : ℂ :=
  biplexPackedComplex 1 p.coeffBitWidth ((p.coeffBitWidth:ℤ)-1)
    (biplexTableFrameCoefficient p stage index).bits 0

/-- Complex embedding of the actual multiplier's rational product components. -/
def biplexTableProductComplex (p : TwiddleP) (coefficient b lane : ℕ) : ℂ :=
  biplexRatComplex (biplexTableProductComponent p coefficient b lane 0)
    (biplexTableProductComponent p coefficient b lane 1)

/-- Actual table multiplication uses the decoded stored coefficient and decoded
source B, without an approximation or ideal arithmetic premise. -/
theorem biplexTableProductComplex_mul (p : TwiddleP) (coefficient b lane : ℕ)
    (hf : coefficient<2^(2*p.coeffBitWidth)) (hl : lane<p.nInputs) :
    biplexTableProductComplex p coefficient b lane=
      biplexPackedComplex 1 p.coeffBitWidth ((p.coeffBitWidth:ℤ)-1) coefficient 0*
        biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane := by
  let cfg := twiddleGeneralMultCfg p
  have hat : busMultComplexAt cfg.lanes lane=cfg.lane := by
    simp [busMultComplexAt,BusMultTwiddleCfg.lanes,
      List.getElem?_eq_getElem (by simpa [cfg,twiddleGeneralMultCfg] using hl : lane<(List.replicate cfg.n cfg.lane).length)]
  have hwa : busMultComplexWidthsA cfg.lanes=List.replicate p.nInputs (2*p.coeffBitWidth) := by
    simp [busMultComplexWidthsA,busMultComplexInputsA,busExpandWidths,cfg,
      BusMultTwiddleCfg.lanes,BusMultTwiddleCfg.lane,twiddleGeneralMultCfg]
  have hwb : busMultComplexWidthsB cfg.lanes=List.replicate p.nInputs (2*p.inputBitWidth) := by
    simp [busMultComplexWidthsB,busMultComplexInputsB,busExpandWidths,cfg,
      BusMultTwiddleCfg.lanes,BusMultTwiddleCfg.lane,twiddleGeneralMultCfg]
  dsimp only [cfg] at hat hwa hwb
  rw [←biplexPackedComplex_replicated p.nInputs p.coeffBitWidth coefficient lane _ hf hl,
    biplexPackedComplex_pair _ _ _ _ _ hl,biplexPackedComplex_pair _ _ _ _ _ hl]
  unfold biplexTableProductComplex biplexTableProductComponent biplexComplexAlgebra
  change biplexRatComplex _ _=_
  simp only [↓reduceIte,busMultComplexAR,busMultComplexAI,busMultComplexBR,busMultComplexBI,
    busMultComplexPairA,busMultComplexPairB,hat,hwa,hwb,cmVal]
  apply Complex.ext
  · simp [biplexRatComplex,BusMultTwiddleCfg.lane,twiddleGeneralMultCfg,BusMultComplexLane.cmultCfg]
  · simp [biplexRatComplex,BusMultTwiddleCfg.lane,twiddleGeneralMultCfg,BusMultComplexLane.cmultCfg]
    ring

end Casper.FFT
