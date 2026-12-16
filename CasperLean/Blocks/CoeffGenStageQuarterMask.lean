/- Source mask dispatch for stage plans selecting the actual shared quarter-cycle cosin. -/
import CasperLean.Blocks.CoeffGenStagePlan
import CasperLean.Blocks.CosinRunQuarterSharedOutput
import Std.Data.String.ToNat

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exact parsed child parameters for the source's store-two, unpacked branch. -/
def coeffGenStageQuarterCosinP (p : CoeffGenP) (stage : ℕ) (bram : String) : CosinP :=
  {output0:="cos",output1:="-sin",indepTheta:=false,phase:=0,
   fraction:=1,store:=2,tableBits:=stage-1,nBits:=p.coeffBitWidth,binPt:=p.coeffBitWidth-1,
   bramLatency:=p.bramLatency,addLatency:=p.addLatency,muxLatency:=1,negLatency:=0,
   convLatency:=p.convLatency,pack:=false,bram:=bram,misc:=p.misc ∨ p.async}

private theorem cgq_split_zero : "0".splitOn "." = ["0"] := by
  have h0 : String.Pos.Raw.atEnd "0" 0 = false := by decide
  have hb : (String.Pos.Raw.get "0" 0 == String.Pos.Raw.get "." 0) = false := by decide
  have hn : String.Pos.Raw.next "0" (String.Pos.Raw.unoffsetBy 0 0) = ⟨1⟩ := by decide
  have h1 : String.Pos.Raw.atEnd "0" ⟨1⟩ = true := by decide
  have hx : String.Pos.Raw.extract "0" 0 ⟨1⟩ = "0" := by decide
  unfold String.splitOn
  simp only [show ("." == "") = false by decide,Bool.false_eq_true,↓reduceIte]
  rw [String.splitOnAux]
  simp only [h0,hb,hn,Bool.false_eq_true,↓reduceIte]
  rw [String.splitOnAux]
  simp only [h1,hx,↓reduceIte,List.reverse_cons,List.reverse_nil,List.nil_append]

/-- Parsing the source-computed mask selects the exact shared child when its
actual storage fields are `pack=off` and `store=2`. -/
theorem coeffGenStage_quarter_parse (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (bram : String) (hbram : plan.cosinParams.lookup "bram"=some bram)
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "2") :
    cosinOfParams (fun k => plan.cosinParams.lookup k) = .ok (coeffGenStageQuarterCosinP p stage bram) := by
  obtain ⟨pl,hpl,_ho,_hbits,hfrac,htb,hout0,hout1,hphase,hindep,hn,hbp,hbrl,hal,hmux,hneg,hconv,hmisc⟩ :=
    coeffGenStage_plan p stage hs hf
  have hsame : pl=plan := Except.ok.inj (hpl.symm.trans hp)
  subst pl
  have h0 : "0".toNat? = some 0 := by
    change (Nat.repr 0).toNat? = some 0
    exact Nat.toNat?_repr 0
  have h1 : "1".toNat? = some 1 := by
    change (Nat.repr 1).toNat? = some 1
    exact Nat.toNat?_repr 1
  have h2 : "2".toNat? = some 2 := by
    change (Nat.repr 2).toNat? = some 2
    exact Nat.toNat?_repr 2
  have hf0 : (0:ℕ).toFloat = (0:Float) := by decide
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [cosinOfParams,coeffGenStageQuarterCosinP,hfrac,htb,hout0,hout1,hphase,hindep,hn,hbp,
      hbrl,hal,hmux,hneg,hconv,hmisc,hbram,hpack,hstore,Prim.onOff,ha,hm,cgq_split_zero,h0,h1,h2,hf0,
      Nat.toString_eq_repr,Nat.toNat?_repr,pure,Except.pure]

/-- The default child binding is the original parsed shared cosin generator. -/
theorem coeffGenStage_quarter_cosin_sem (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (bram : String) (hbram : plan.cosinParams.lookup "bram"=some bram)
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "2")
    (ins : Array (Array (Option TV))) (T : ℕ) :
    coeffGenTableCosin plan none ins T = Netlist.sem 64 (cosin (coeffGenStageQuarterCosinP p stage bram)) ins T := by
  simp [coeffGenTableCosin,coeffGenStage_quarter_parse p stage hs hf plan hp bram hbram hpack hstore,
    bind,Except.bind]

end Casper.Blocks
