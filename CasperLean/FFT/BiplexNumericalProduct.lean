/- Full-precision complex product bounds from the actual source width/BP. -/
import CasperLean.FFT.BiplexNumericalError

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Two products of signed components fit the source complex-result width,
including the minimum negative input endpoints. -/
theorem biplexSignedProducts_range (wa wb : ℕ) (hwa : 0<wa) (hwb : 0<wb)
    (ar ai br bi : ℤ) (har : BiplexSignedRange wa ar) (hai : BiplexSignedRange wa ai)
    (hbr : BiplexSignedRange wb br) (hbi : BiplexSignedRange wb bi) (sub : Bool) :
    BiplexSignedRange (wa+wb+1) (if sub then ar*br-ai*bi else ar*br+ai*bi) := by
  let A : ℤ := 2^(wa-1)
  let B : ℤ := 2^(wb-1)
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  have hab (a b : ℤ) (ha : BiplexSignedRange wa a) (hb : BiplexSignedRange wb b) :
      |a*b|≤A*B := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨ha.1,le_of_lt ha.2⟩)
      (abs_le.mpr ⟨hb.1,le_of_lt hb.2⟩) (abs_nonneg _) (le_of_lt hA)
  have hr := hab ar br har hbr
  have hi := hab ai bi hai hbi
  have he : (2:ℤ)^(wa+wb)=4*(A*B) := by
    rw [show wa+wb=(wa-1)+(wb-1)+2 by omega,pow_add,pow_add]
    unfold A B
    norm_num
    ring
  have hp : 0<A*B := mul_pos hA hB
  have hsum : |ar*br+ai*bi|≤2*(A*B) := le_trans (abs_add_le _ _) (by omega)
  have hsub : |ar*br-ai*bi|≤2*(A*B) := le_trans (abs_sub _ _) (by omega)
  unfold BiplexSignedRange
  simp only [Nat.add_sub_cancel,he]
  cases sub
  · simp only [Bool.false_eq_true,↓reduceIte]
    obtain ⟨hl,hh⟩ := abs_le.mp hsum
    constructor <;> omega
  · simp only [↓reduceIte]
    obtain ⟨hl,hh⟩ := abs_le.mp hsub
    constructor <;> omega

/-- The source result width wa+wb+1 makes either complex orientation representable.
The four inputs are fitted actual component words; no overflow hypothesis remains. -/
theorem biplexComplex_fullPrecision_range (c : CmultSyncCfg)
    (hwa : 0<c.wa) (hwb : 0<c.wb) (hwo : c.wo=c.wa+c.wb+1)
    (ar ai br bi : ℕ) (har : ar<2^c.wa) (hai : ai<2^c.wa) (hbr : br<2^c.wb) (hbi : bi<2^c.wb) :
    BiplexSignedRange c.wo (cmReal c ar ai br bi) ∧
      BiplexSignedRange c.wo (cmImag c ar ai br bi) := by
  have hAR : BiplexSignedRange c.wa (cmVal c.wa ar) := ofBits_signed_bounds c.wa ar hwa har
  have hAI : BiplexSignedRange c.wa (cmVal c.wa ai) := ofBits_signed_bounds c.wa ai hwa hai
  have hBR : BiplexSignedRange c.wb (cmVal c.wb br) := ofBits_signed_bounds c.wb br hwb hbr
  have hBI : BiplexSignedRange c.wb (cmVal c.wb bi) := ofBits_signed_bounds c.wb bi hwb hbi
  rw [hwo]
  cases hc : c.conj
  · simp only [cmReal,cmImag,hc,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    exact ⟨biplexSignedProducts_range c.wa c.wb hwa hwb _ _ _ _ hAR hAI hBR hBI true,
      biplexSignedProducts_range c.wa c.wb hwa hwb _ _ _ _ hAI hAR hBR hBI false⟩
  · simp only [cmReal,cmImag,hc,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    exact ⟨biplexSignedProducts_range c.wa c.wb hwa hwb _ _ _ _ hAR hAI hBR hBI false,
      biplexSignedProducts_range c.wa c.wb hwa hwb _ _ _ _ hAI hAR hBR hBI true⟩

/-- With the emitted product BP, neither rounding nor overflow changes either
component. This holds for every configured quantizer/overflow policy. -/
theorem biplexComplex_fullPrecision_decoded (c : CmultSyncCfg)
    (hwa : 0<c.wa) (hwb : 0<c.wb) (hwo : c.wo=c.wa+c.wb+1) (hbp : c.bpo=c.bpa+c.bpb)
    (ar ai br bi : ℕ) (har : ar<2^c.wa) (hai : ai<2^c.wa) (hbr : br<2^c.wb) (hbi : bi<2^c.wb) :
    ofBits true c.wo ((cmOutput c ar ai br bi).bits/2^c.wo%2^c.wo)=cmReal c ar ai br bi ∧
      ofBits true c.wo ((cmOutput c ar ai br bi).bits%2^c.wo)=cmImag c ar ai br bi := by
  have hw : 0<c.wo := by omega
  obtain ⟨hr,hi⟩ := biplexComplex_fullPrecision_range c hwa hwb hwo ar ai br bi har hai hbr hbi
  obtain ⟨hR,hI⟩ := cmOutput_decoded c hw ar ai br bi
  rw [hbp,requant_same,biplexFit_exact c.o c.wo _ hw hr] at hR
  rw [hbp,requant_same,biplexFit_exact c.o c.wo _ hw hi] at hI
  exact ⟨hR,hI⟩

/-- Exact rational multiplication for the full-precision source product, with
range and discarded-bit obligations discharged by width and BP. -/
theorem biplexComplex_fullPrecision_dyadic (c : CmultSyncCfg) (hc : c.conj=false)
    (hwa : 0<c.wa) (hwb : 0<c.wb) (hwo : c.wo=c.wa+c.wb+1) (hbp : c.bpo=c.bpa+c.bpb)
    (ar ai br bi : ℕ) (har : ar<2^c.wa) (hai : ai<2^c.wa) (hbr : br<2^c.wb) (hbi : bi<2^c.wb) :
    biplexComplexDecoded c (cmOutput c ar ai br bi).bits=
      let A := (biplexDyadic c.bpa (cmVal c.wa ar),biplexDyadic c.bpa (cmVal c.wa ai))
      let B := (biplexDyadic c.bpb (cmVal c.wb br),biplexDyadic c.bpb (cmVal c.wb bi))
      (A.1*B.1-A.2*B.2,A.2*B.1+A.1*B.2) := by
  have hw : 0<c.wo := by omega
  obtain ⟨hr,hi⟩ := biplexComplex_fullPrecision_range c hwa hwb hwo ar ai br bi har hai hbr hbi
  apply biplexComplex_exact c hc hw ar ai br bi
  · simpa [hbp,requant_same] using hr
  · simpa [hbp,requant_same] using hi
  · simp [biplexQuantDen,hbp]
  · simp [biplexQuantDen,hbp]

/-- Rational complex multiplication of decoded source words, without any ROM
approximation assumption. -/
def biplexComplexAlgebra (c : CmultSyncCfg) (ar ai br bi : ℕ) : ℚ × ℚ :=
  let A := (biplexDyadic c.bpa (cmVal c.wa ar),biplexDyadic c.bpa (cmVal c.wa ai))
  let B := (biplexDyadic c.bpb (cmVal c.wb br),biplexDyadic c.bpb (cmVal c.wb bi))
  (A.1*B.1-A.2*B.2,A.2*B.1+A.1*B.2)

/-- Full-precision exactness on an actual packed multiplier lane. Split fields
supply fitted operands even when the incoming packed words are unrestricted. -/
theorem biplexMultNow_fullPrecision (ls : List BusMultComplexLane) (x y i : ℕ)
    (hi : i<ls.length) (hwa : 0<(busMultComplexAt ls i).a.width)
    (hwb : 0<(busMultComplexAt ls i).b.width)
    (hwo : (busMultComplexAt ls i).outputWidth=
      (busMultComplexAt ls i).a.width+(busMultComplexAt ls i).b.width+1)
    (hbp : (busMultComplexAt ls i).outputBp=
      (busMultComplexAt ls i).a.bp+(busMultComplexAt ls i).b.bp) :
    biplexComplexDecoded (busMultComplexAt ls i).cmultCfg
      (Casper.field (busMultComplexOutputWidths ls) (biplexMultNow ls x y).bits i)=
      biplexComplexAlgebra (busMultComplexAt ls i).cmultCfg
        (busMultComplexAR ls x i) (busMultComplexAI ls x i)
        (busMultComplexBR ls y i) (busMultComplexBI ls y i) := by
  obtain ⟨har,hai⟩ := busMultComplexA_fit ls x i hi
  obtain ⟨hbr,hbi⟩ := busMultComplexB_fit ls y i hi
  rw [biplexMultNow_field ls x y i hi]
  exact biplexComplex_fullPrecision_dyadic (busMultComplexAt ls i).cmultCfg rfl hwa hwb hwo hbp
    _ _ _ _ har hai hbr hbi

/-- The original scalar-coefficient source mask has exactly full product
precision; all conditions follow from its emitted width/BP fields. -/
theorem biplexTableProduct_exact (p : TwiddleP) (hw : 0<p.inputBitWidth) (hc : 0<p.coeffBitWidth)
    (coefficient b i : ℕ) (hi : i<p.nInputs) :
    let cfg := twiddleGeneralMultCfg p
    let a := replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient
    biplexComplexDecoded cfg.lane.cmultCfg
      (Casper.field (busMultComplexOutputWidths cfg.lanes) (biplexMultNow cfg.lanes a b).bits i)=
      biplexComplexAlgebra cfg.lane.cmultCfg
        (busMultComplexAR cfg.lanes a i) (busMultComplexAI cfg.lanes a i)
        (busMultComplexBR cfg.lanes b i) (busMultComplexBI cfg.lanes b i) := by
  let cfg := twiddleGeneralMultCfg p
  have hil : i<cfg.lanes.length := by simpa [cfg,twiddleGeneralMultCfg,BusMultTwiddleCfg.lanes] using hi
  have hat : busMultComplexAt cfg.lanes i=cfg.lane := by
    simp [busMultComplexAt,BusMultTwiddleCfg.lanes,
      List.getElem?_eq_getElem (by simpa [cfg,twiddleGeneralMultCfg] using hi : i<(List.replicate cfg.n cfg.lane).length)]
  have hwa : 0<(busMultComplexAt cfg.lanes i).a.width := by
    rw [hat]
    exact hc
  have hwb : 0<(busMultComplexAt cfg.lanes i).b.width := by
    rw [hat]
    exact hw
  have hwo : (busMultComplexAt cfg.lanes i).outputWidth=
      (busMultComplexAt cfg.lanes i).a.width+(busMultComplexAt cfg.lanes i).b.width+1 := by
    rw [hat]
    change p.inputBitWidth+p.coeffBitWidth+1=p.coeffBitWidth+p.inputBitWidth+1
    omega
  have hbp : (busMultComplexAt cfg.lanes i).outputBp=
      (busMultComplexAt cfg.lanes i).a.bp+(busMultComplexAt cfg.lanes i).b.bp := by
    rw [hat]
    change p.binPtIn+(p.coeffBitWidth:ℤ)-1=(p.coeffBitWidth:ℤ)-1+p.binPtIn
    omega
  simpa only [hat] using biplexMultNow_fullPrecision cfg.lanes
    (replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient) b i hil hwa hwb hwo hbp

/-- In particular, the actual source frame coefficient is multiplied exactly
before the following converter. Its machine ROM word remains explicit. -/
theorem biplexTableFrameProduct_exact (p : TwiddleP) (stage : ℕ)
    (hw : 0<p.inputBitWidth) (hc : 0<p.coeffBitWidth) (index b i : ℕ) (hi : i<p.nInputs) :
    let cfg := twiddleGeneralMultCfg p
    let a := replicatedBits p.nInputs (2*p.coeffBitWidth) (biplexTableFrameCoefficient p stage index).bits
    biplexComplexDecoded cfg.lane.cmultCfg
      (Casper.field (busMultComplexOutputWidths cfg.lanes) (biplexMultNow cfg.lanes a b).bits i)=
      biplexComplexAlgebra cfg.lane.cmultCfg
        (busMultComplexAR cfg.lanes a i) (busMultComplexAI cfg.lanes a i)
        (busMultComplexBR cfg.lanes b i) (busMultComplexBI cfg.lanes b i) :=
  biplexTableProduct_exact p hw hc (biplexTableFrameCoefficient p stage index).bits b i hi

end Casper.FFT
