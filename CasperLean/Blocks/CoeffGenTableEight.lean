/- Exact eight-entry full-cycle coefficient table, including source masks and actual runner. -/
import CasperLean.Blocks.CoeffGenTableRunProofs
import CasperLean.Blocks.CoeffGenTableAddressLemmas
import Std.Data.String.ToNat
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def cgEightParams (p : CoeffGenP) : CoeffGenP :=
  {p with FFTSize:=3,coeffs:=[0,1,2,3,4,5,6,7],stepPeriod:=0,coeffSharing:=false,coeffDecimation:=false}

def cgEightPlan (p : CoeffGenP) : CoeffGenTablePlan :=
  ⟨true,3,[("output0","cos"),("output1","-sin"),("phase","0"),
     ("fraction","0"),("table_bits","3"),("n_bits",toString p.coeffBitWidth),
     ("bin_pt",toString (p.coeffBitWidth-1)),("bram_latency",toString p.bramLatency),
     ("add_latency",toString p.addLatency),("mux_latency","1"),("neg_latency","0"),
     ("conv_latency",toString p.convLatency),("store","0"),("pack","on"),
     ("bram",if (8:ℚ)*2*p.coeffBitWidth > (2:ℚ)^p.coeffsBitLimit then "BRAM" else "distributed RAM"),
     ("misc",Prim.onOff (p.misc ∨ p.async))]⟩

private theorem eights_all : ∀ x < 5,
      ([2,3,4,5,6,7] : List ℤ)[x]?.getD 0 - ([1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0 =
      ([1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0 - ([0,1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0 := by
    intro x hx
    interval_cases x <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem coeffGenEight_eq_plan (p : CoeffGenP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    coeffGen (cgEightParams p) override = do
      let pl ← coeffGenTablePlan (cgEightParams p)
      return (coeffGenTableDrawing (cgEightParams p) pl override).clean := by
  have hallEq := propext (iff_true_intro eights_all)
  cases ha : p.async <;> cases hm : p.misc
  all_goals
    simp [coeffGen,coeffGenTablePlan,coeffGenTableDrawing,coeffGenTablePack,coeffGenStaticPack,
      coeffGenTableReverse,coeffGenTableLookup,coeffGenTableCosin,cgEightParams,ha,hm,
      List.append_assoc,log2Pow2]
    simp_rw [hallEq]
    norm_num
    rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem coeffGenEight_plan (p : CoeffGenP) : coeffGenTablePlan (cgEightParams p) = .ok (cgEightPlan p) := by
  have hallEq := propext (iff_true_intro eights_all)
  have hnone : ¬ ∃ x < 5,
      ([2,3,4,5,6,7] : List ℤ)[x]?.getD 0 - ([1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0 ≠
      ([1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0 - ([0,1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0 := by
    rintro ⟨x,hx,hbad⟩
    exact hbad (eights_all x hx)
  have hnoneEq := propext (iff_false_intro hnone)
  have hallb : (List.range 5).all (fun x =>
      (([2,3,4,5,6,7] : List ℤ)[x]?.getD 0 - ([1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0 ==
      ([1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0 - ([0,1,2,3,4,5,6,7] : List ℤ)[x]?.getD 0)) = true := by decide
  have hfloor : (0:ℚ).floor = 0 := by decide
  have hfloat : num2str (Float.ofInt 0 / Float.ofNat 1) = "0" := by decide
  cases ha : p.async <;> cases hm : p.misc
  all_goals
    simp [coeffGenTablePlan,cgEightParams,cgEightPlan,log2Pow2,ha,hm]
    simp_rw [hallEq,hnoneEq,hallb]
    norm_num [hfloat,hfloor]
    rfl


/-- The actual parsed packed-ROM cosin child of the eight-entry source plan. -/
def cgEightCosinP (p : CoeffGenP) : CosinP :=
  {output0:="cos",output1:="-sin",indepTheta:=false,phase:=0,
   fraction:=0,store:=0,tableBits:=3,nBits:=p.coeffBitWidth,binPt:=p.coeffBitWidth-1,
   bramLatency:=p.bramLatency,addLatency:=p.addLatency,muxLatency:=1,negLatency:=0,
   convLatency:=p.convLatency,pack:=true,
   bram:=if (8:ℚ)*2*p.coeffBitWidth > (2:ℚ)^p.coeffsBitLimit then "BRAM" else "distributed RAM",
   misc:=p.misc ∨ p.async}

private theorem cgEight_split_zero : "0".splitOn "." = ["0"] := by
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

theorem coeffGenEight_cosinOfParams (p : CoeffGenP) :
    cosinOfParams (fun k => (cgEightPlan p).cosinParams.lookup k) = .ok (cgEightCosinP p) := by
  have h0 : "0".toNat? = some 0 := by
    change (Nat.repr 0).toNat? = some 0
    exact Nat.toNat?_repr 0
  have h1 : "1".toNat? = some 1 := by
    change (Nat.repr 1).toNat? = some 1
    exact Nat.toNat?_repr 1
  have h3 : "3".toNat? = some 3 := by
    change (Nat.repr 3).toNat? = some 3
    exact Nat.toNat?_repr 3
  have hf : (0:ℕ).toFloat = (0:Float) := by decide
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [cosinOfParams,cgEightPlan,cgEightCosinP,Prim.onOff,List.lookup,ha,hm,
      Nat.toString_eq_repr,Nat.toNat?_repr,pure,Except.pure,cgEight_split_zero,h0,h1,h3,hf]

theorem coeffGenEight_generate (p : CoeffGenP)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    coeffGen (cgEightParams p) override = .ok (coeffGenTableDrawing (cgEightParams p) (cgEightPlan p) override) := by
  rw [coeffGenEight_eq_plan p override,coeffGenEight_plan p]
  simp only [bind,Except.bind,pure,Except.pure,coeffGenTableDrawing_clean]

def cgEightContext (p : CoeffGenP) : CGTableContext := ⟨cgEightParams p,cgEightPlan p,none⟩

theorem coeffGenEight_sem (p : CoeffGenP) (fuel T : ℕ) (ins : Array CGTableStream) :
    Netlist.sem fuel (coeffGen (cgEightParams p) none) ins T =
      coeffGenTableRunStreams (cgEightContext p) ins T := by
  rw [coeffGenEight_generate p none]
  exact coeffGenTableDrawing_run (cgEightContext p) ins T

/-- The child call uses the actual parsed cosin generator, with no numerical oracle. -/
theorem coeffGenEight_cosin_sem (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ) :
    coeffGenTableCosin (cgEightPlan p) none ins T = Netlist.sem 64 (cosin (cgEightCosinP p)) ins T := by
  simp [coeffGenTableCosin,coeffGenEight_cosinOfParams p,bind,Except.bind]

/-- With no resets or stalls the actual source's address traverses the bit-reversed 0..7 order. -/
theorem coeffGenEight_free_address (p : CoeffGenP) (ins : Array CGTableStream) (T t : ℕ) (ht : t≤T)
    (hr : ∀ s<t, (ins[0]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl false))
    (he : p.async=true → ∀ s<t, (ins[1]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl true)) :
    (cgtAddress (cgEightContext p) ins T)[t]?.getD none =
      some ⟨{w:=3},(cgBitRev 3 (t%8 : ℤ)).toNat⟩ := by
  have hv := cgtAddress_value (cgEightContext p) ins T t ht (by simp [cgEightContext,cgEightPlan])
    (fun _ => false) (fun _ => true) hr (by simpa [cgEightContext,cgEightParams] using he)
  rw [cgtAddressIndex_free] at hv
  simpa [cgEightContext,cgEightPlan,cgEightParams] using hv

end Casper.Blocks
