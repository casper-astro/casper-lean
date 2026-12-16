/- Source table multiplication followed by its actual fixed-point conversion. -/
import CasperLean.FFT.BiplexDecodedLocal

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Real/imaginary fields inside a packed complex lane have the source's
interleaved component numbering. -/
theorem biplexField_pair (n w x i c : ℕ) (hi : i<n) (hc : c<2) :
    field [w,w] (field (List.replicate n (2*w)) x i) c=
      field (List.replicate (2*n) w) x (2*i+c) := by
  have hic : 2*i+c<2*n := by omega
  rw [biplexField_field_replicate n (2*w) _ _ hi,
    biplexField_field_replicate (2*n) w _ _ hic]
  interval_cases c
  · change (x/2^((n-i-1)*(2*w))%2^(2*w))/2^w%2^w=
      x/2^((2*n-(2*i+0)-1)*w)%2^w
    rw [biplexField_mod_div_low _ _ _ _ (by omega),Nat.div_div_eq_div_mul,←pow_add]
    have he : (n-i-1)*(2*w)+w=(2*n-(2*i+0)-1)*w := by
      have hn : (n-i-1)*2+1=2*n-(2*i+0)-1 := by omega
      nlinarith
    rw [he]
  · have hlow (y : ℕ) : field [w,w] y 1=y%2^w := by simp [field]
    rw [hlow,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : w≤2*w))]
    have he : (n-i-1)*(2*w)=(2*n-(2*i+1)-1)*w := by
      have hn : (n-i-1)*2=2*n-(2*i+1)-1 := by omega
      nlinarith
    rw [he]

/-- Encoded product integer entering the actual table converter. -/
def biplexTableInteger (p : TwiddleP) (coefficient b i : ℕ) : ℤ :=
  ofBits true (p.inputBitWidth+p.coeffBitWidth+1)
    (field (List.replicate (2*p.nInputs) (p.inputBitWidth+p.coeffBitWidth+1))
      (biplexMultNow (twiddleGeneralMultCfg p).lanes
        (replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient) b).bits i)

/-- The exact rational conversion residual of one source table component. -/
def biplexTableResidual (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (coefficient b i : ℕ) : ℚ :=
  biplexRationalError o q.mode (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn
    (biplexTableInteger p coefficient b i)*(2:ℚ)^(-p.binPtIn)

/-- Decode the actual extra-bit table output, retaining its real converter. -/
theorem biplexTableNow_dyadic (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (coefficient b i : ℕ) (hi : i<2*p.nInputs) :
    biplexDyadic p.binPtIn (ofBits true (p.inputBitWidth+1)
      (field (List.replicate (2*p.nInputs) (p.inputBitWidth+1))
        (biplexTableNow p q o coefficient b).bits i))=
      biplexDyadic (p.binPtIn+p.coeffBitWidth-1) (biplexTableInteger p coefficient b i)+
        biplexTableResidual p q o coefficient b i := by
  rw [biplexTableNow_field p q o coefficient b i hi]
  change biplexDyadic p.binPtIn (biplexDecoded o q.mode _ _ _ _) = _
  have h := biplexDyadic_error o q.mode (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1)
    p.binPtIn (biplexTableInteger p coefficient b i)
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Actual full-precision product components equal rational complex
multiplication of the source coefficient and B fields. -/
theorem biplexTableInteger_complex (p : TwiddleP) (hw : 0<p.inputBitWidth)
    (hc : 0<p.coeffBitWidth) (coefficient b i : ℕ) (hi : i<p.nInputs) :
    (biplexDyadic (p.binPtIn+p.coeffBitWidth-1) (biplexTableInteger p coefficient b (2*i)),
      biplexDyadic (p.binPtIn+p.coeffBitWidth-1) (biplexTableInteger p coefficient b (2*i+1)))=
      let cfg := twiddleGeneralMultCfg p
      let a := replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient
      biplexComplexAlgebra cfg.lane.cmultCfg
        (busMultComplexAR cfg.lanes a i) (busMultComplexAI cfg.lanes a i)
        (busMultComplexBR cfg.lanes b i) (busMultComplexBI cfg.lanes b i) := by
  have h := biplexTableProduct_exact p hw hc coefficient b i hi
  dsimp only at h
  have hwidth : busMultComplexOutputWidths (twiddleGeneralMultCfg p).lanes=
      List.replicate p.nInputs (2*(p.inputBitWidth+p.coeffBitWidth+1)) := by
    simp [busMultComplexOutputWidths,BusMultTwiddleCfg.lanes,twiddleGeneralMultCfg,BusMultTwiddleCfg.lane]
  rw [hwidth] at h
  have h0 := biplexField_pair p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (biplexMultNow (twiddleGeneralMultCfg p).lanes
      (replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient) b).bits i 0 hi (by omega)
  have h1 := biplexField_pair p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (biplexMultNow (twiddleGeneralMultCfg p).lanes
      (replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient) b).bits i 1 hi (by omega)
  simp only [Nat.add_zero] at h0
  dsimp only [biplexComplexDecoded] at h
  change (biplexDyadic (p.binPtIn+p.coeffBitWidth-1) (ofBits true (p.inputBitWidth+p.coeffBitWidth+1) _),
    biplexDyadic (p.binPtIn+p.coeffBitWidth-1) (ofBits true (p.inputBitWidth+p.coeffBitWidth+1) _))=_ at h
  change _/2^(p.inputBitWidth+p.coeffBitWidth+1)%2^(p.inputBitWidth+p.coeffBitWidth+1)=_ at h0
  have hlow (z : ℕ) : field [p.inputBitWidth+p.coeffBitWidth+1,p.inputBitWidth+p.coeffBitWidth+1] z 1=
      z%2^(p.inputBitWidth+p.coeffBitWidth+1) := by simp [field]
  rw [hlow] at h1
  have hwo : (twiddleGeneralMultCfg p).lane.cmultCfg.wo=p.inputBitWidth+p.coeffBitWidth+1 := rfl
  rw [hwo] at h
  rw [h0,h1] at h
  exact h

/-- One component of rational complex multiplication by the actual stored word. -/
def biplexTableProductComponent (p : TwiddleP) (coefficient b lane c : ℕ) : ℚ :=
  let cfg := twiddleGeneralMultCfg p
  let a := replicatedBits p.nInputs (2*p.coeffBitWidth) coefficient
  let product := biplexComplexAlgebra cfg.lane.cmultCfg
    (busMultComplexAR cfg.lanes a lane) (busMultComplexAI cfg.lanes a lane)
    (busMultComplexBR cfg.lanes b lane) (busMultComplexBI cfg.lanes b lane)
  if c=0 then product.1 else product.2

/-- Actual table output equals source-word complex multiplication plus exactly
its following conversion residual, for both real and imaginary components. -/
theorem biplexTableNow_component (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (hw : 0<p.inputBitWidth) (hcw : 0<p.coeffBitWidth)
    (coefficient b lane c : ℕ) (hl : lane<p.nInputs) (hc : c<2) :
    biplexDyadic p.binPtIn (ofBits true (p.inputBitWidth+1)
      (field (List.replicate (2*p.nInputs) (p.inputBitWidth+1))
        (biplexTableNow p q o coefficient b).bits (2*lane+c)))=
      biplexTableProductComponent p coefficient b lane c+
        biplexTableResidual p q o coefficient b (2*lane+c) := by
  rw [biplexTableNow_dyadic p q o coefficient b _ (by omega)]
  have h := biplexTableInteger_complex p hw hcw coefficient b lane hl
  congr 1
  interval_cases c
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

end Casper.FFT
