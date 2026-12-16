/- Exact retained-source packed complex multiply/convert algebra. All component
ranges follow from typed18-bit fields; no no-overflow/output premise is used. -/
import CasperLean.Migration.M2025a.TwiddleCounterComposition
import CasperLean.FFT.FftBiplexEightResolvedTwiddleTiming
import CasperLean.FFT.BiplexLocalWords

namespace Casper.Migration.M2025a.TwiddleSourceAlgebra
open Casper.Fixed Casper.Blocks Casper.FFT Casper.HW
open Casper.Migration.M2025a SignedProduct TwiddleArithmetic
set_option maxHeartbeats 1200000

def lane : BusMultComplexLane := ⟨⟨18,17,true⟩,⟨18,17,true⟩,37,34,true,.truncate,.wrap⟩
def converter : List BusConvertLane := busConvertUniformRealLanes 1 37 19 34 17 true true .roundInf .saturate

def component (imaginary : Bool) (a b : Fin (2^36)) : Int :=
  if imaginary then
    ofBits true 18 (select .imaginary a).val * ofBits true 18 (select .real b).val +
    ofBits true 18 (select .real a).val * ofBits true 18 (select .imaginary b).val
  else
    ofBits true 18 (select .real a).val * ofBits true 18 (select .real b).val -
    ofBits true 18 (select .imaginary a).val * ofBits true 18 (select .imaginary b).val

theorem component_range (imaginary : Bool) (a b : Fin (2^36)) :
    -(2:Int)^36≤component imaginary a b ∧ component imaginary a b<(2:Int)^36 := by
  have hrr := product_range (select .real a) (select .real b)
  have hii := product_range (select .imaginary a) (select .imaginary b)
  have hir := product_range (select .imaginary a) (select .real b)
  have hri := product_range (select .real a) (select .imaginary b)
  cases imaginary <;> norm_num [component] at hrr hii hir hri ⊢ <;> omega

theorem select_real (w : Fin (2^36)) : (select .real w).val=w.val/2^18 := by
  have hw := w.isLt
  norm_num [select,Casper.field] at hw ⊢
  omega

theorem select_imaginary (w : Fin (2^36)) : (select .imaginary w).val=w.val%2^18 := by
  simp [select,Casper.field]

theorem word_wrap (z : Int) : toBits 37 (fit .wrap true 37 z)=toBits 37 z := by
  unfold fit toBits
  norm_num
  split_ifs <;> omega

theorem cmword (z : Int) : cmWord lane.cmultCfg z=toBits 37 z := by
  change toBits 37 (fit .wrap true 37 (requant .truncate z 34 34))=toBits 37 z
  simpa [requant] using word_wrap z

def productBits (a b : Fin (2^36)) : Nat :=
  Casper.concat [(toBits 37 (component false a b),37),(toBits 37 (component true a b),37)]

theorem mult_now (a b : Fin (2^36)) :
    (biplexMultNow [lane] a.val b.val).bits=productBits a b := by
  have ha : a.val%68719476736=a.val := by simpa using Nat.mod_eq_of_lt a.isLt
  have hb : b.val%68719476736=b.val := by simpa using Nat.mod_eq_of_lt b.isLt
  simp [biplexMultNow,busMultComplexOutput,busMultComplexLaneValue,BusMultComplexLatency.total,
    delayed,busMultComplexAt,busMultComplexAR,busMultComplexAI,busMultComplexBR,busMultComplexBI,
    busMultComplexPairA,busMultComplexPairB,busMultComplexWidthsA,busMultComplexWidthsB,
    busMultComplexInputsA,busMultComplexInputsB,busExpandWidths,lane,Casper.field,ha,hb,
    cmOutput,cmWord,BusMultComplexLane.cmultCfg,cmReal,cmImag,cmVal,requant,word_wrap,
    productBits,component,select_real,select_imaginary,Casper.concat]

theorem converter_lane0 (word : Nat) :
    busConvertLaneWord converter 0 word = quantized (ofBits true 37 (Casper.field [37,37] word 0)) := by
  norm_num [busConvertLaneWord,converter,busConvertUniformRealLanes,busConvertUniformLane,
    busConvertInputWidths,busConvertInputs,busExpandWidths,BusConvertQuant.mode,requant,quantized]

theorem converter_lane1 (word : Nat) :
    busConvertLaneWord converter 1 word = quantized (ofBits true 37 (Casper.field [37,37] word 1)) := by
  norm_num [busConvertLaneWord,converter,busConvertUniformRealLanes,busConvertUniformLane,
    busConvertInputWidths,busConvertInputs,busExpandWidths,BusConvertQuant.mode,requant,quantized]

theorem convert_words (re im : Fin (2^37)) :
    (biplexConvertNow converter (Casper.concat [(re.val,37),(im.val,37)])).bits =
      Casper.concat [(quantized (ofBits true 37 re.val),19),(quantized (ofBits true 37 im.val),19)] := by
  have hf : Casper.Fits [(re.val,37),(im.val,37)] := by
    intro pair hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact re.isLt
    · exact im.isLt
  have hr : Casper.field [37,37] (Casper.concat [(re.val,37),(im.val,37)]) 0=re.val := by
    simpa using Casper.field_concat _ hf 0 (by simp)
  have hi : Casper.field [37,37] (Casper.concat [(re.val,37),(im.val,37)]) 1=im.val := by
    simpa using Casper.field_concat _ hf 1 (by simp)
  rw [biplexConvertNow_bits]
  change Casper.concat
    [(busConvertLaneWord converter 0 (Casper.concat [(re.val,37),(im.val,37)]),19),
     (busConvertLaneWord converter 1 (Casper.concat [(re.val,37),(im.val,37)]),19)]=_
  rw [converter_lane0,converter_lane1,hr,hi]

theorem table_now (a b : Fin (2^36)) :
    (biplexTableNow fftBiplexEightResolvedTwiddleP .roundInf .saturate a.val b.val).bits =
      Casper.concat [(quantized (component false a b),19),(quantized (component true a b),19)] := by
  change (biplexConvertNow converter
    (biplexMultNow [lane] (replicatedBits 1 36 a.val) b.val).bits).bits=_
  have he : replicatedBits 1 36 a.val=a.val := by simp [replicatedBits,Casper.concat]
  rw [he,mult_now]
  let re : Fin (2^37) := ⟨toBits 37 (component false a b),toBits_lt _ _⟩
  let im : Fin (2^37) := ⟨toBits 37 (component true a b),toBits_lt _ _⟩
  rw [show productBits a b=Casper.concat [(re.val,37),(im.val,37)] by rfl,convert_words]
  rw [show ofBits true 37 re.val=component false a b by
    exact ofBits_toBits_signed 37 _ (by decide) (component_range false a b).1 (component_range false a b).2,
    show ofBits true 37 im.val=component true a b by
    exact ofBits_toBits_signed 37 _ (by decide) (component_range true a b).1 (component_range true a b).2]

#print axioms component_range
#print axioms mult_now
#print axioms convert_words
#print axioms table_now
end Casper.Migration.M2025a.TwiddleSourceAlgebra
