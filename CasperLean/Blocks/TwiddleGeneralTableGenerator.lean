/- Actual general twiddle with a source-computed table coefficient child. -/
import CasperLean.Blocks.TwiddleGeneralRunProofs
import CasperLean.Blocks.CoeffGenTablePlanBridge

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Every child is its actual proved runner; the coefficient child retains its parsed cosin. -/
def twiddleGeneralTableContext (p : TwiddleP) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) : TwiddleGeneralRunContext where
  p := p
  quant := q.code
  overflow := twiddleGeneralOverflowValue o
  coeff := coeffGenTableRunStreams ⟨twiddleGeneralCoeffParams p,plan,none⟩
  mult := fun ins T => busMultTwiddleRunStreams (twiddleGeneralMultCfg p)
    (twiddleGeneralMultLatency p) true (twiddleGeneralMultImpl p) ins T
  convert := fun ins T => busConvertRunStreams
    (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
      (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o)
    p.convLatency true ins T

def twiddleGeneralTableDrawing (p : TwiddleP) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) : Netlist TW := (twiddleGeneralTableContext p plan q o).graph

/-- Successful source planning resolves the actual table child, with no coefficient oracle. -/
theorem twiddleGeneralTable_coeff_subSem (p : TwiddleP) (plan : CoeffGenTablePlan)
    (hf : 0<p.FFTSize) (hl : 2≤p.coeffs.length)
    (hp : coeffGenTablePlan (twiddleGeneralCoeffParams p)=.ok plan) :
    subSem (coeffGen (twiddleGeneralCoeffParams p) none) =
      .ok (coeffGenTableRunStreams ⟨twiddleGeneralCoeffParams p,plan,none⟩) := by
  rcases hcs : p.coeffs with _ | ⟨a,cs⟩
  · simp [hcs] at hl
  rcases cs with _ | ⟨b,cs⟩
  · simp [hcs] at hl
  rw [coeffGenTable_generate (twiddleGeneralCoeffParams p) a b cs
    (by simpa [twiddleGeneralCoeffParams] using (Nat.ne_of_gt hf))
    (by simpa [twiddleGeneralCoeffParams] using hcs) none plan hp]
  change Except.ok (fun ins T => (CGTableContext.graph ⟨twiddleGeneralCoeffParams p,plan,none⟩).run ins T) = _
  congr 1
  funext ins T
  exact coeffGenTableDrawing_run ⟨twiddleGeneralCoeffParams p,plan,none⟩ ins T

/-- Actual general-twiddle initializer for any successful source table plan. -/
theorem twiddleGeneralTable_generate (p : TwiddleP) (plan : CoeffGenTablePlan)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize) (hi : 0<p.inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
    (hfan : 0<p.maxFanout) (hfloat : p.floatingPoint=false) (hl : 2≤p.coeffs.length)
    (hp : coeffGenTablePlan (twiddleGeneralCoeffParams p)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o) :
    twiddleGeneral p none=.ok (twiddleGeneralTableDrawing p plan q o) := by
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨hn,hi,hc,hbp,hfan⟩
  have hcg := twiddleGeneralTable_coeff_subSem p plan hf hl hp
  have hbm : subSem (busMult (twiddleGeneralMultParams p)) =
      .ok (fun ins T => busMultTwiddleRunStreams (twiddleGeneralMultCfg p)
        (twiddleGeneralMultLatency p) true (twiddleGeneralMultImpl p) ins T) := by
    rw [twiddleGeneralMultParams_eq]
    exact busMultTwiddle_subSem _ _ true _ hv
  have hq' : twiddleGeneralQuantCode p.quantization=.ok q.code := by simp [hq]
  have ho' : twiddleGeneralOverflowCode p.overflow=.ok (twiddleGeneralOverflowValue o) := by simp [ho]
  have h := twiddleGeneral_generate_resolved p (by omega) (by omega) hfloat none
    _ _ _ hcg hbm q.code (twiddleGeneralOverflowValue o) hq' ho'
    (twiddleGeneralConvert_subSem p hn q o)
  simpa [twiddleGeneralTableDrawing,twiddleGeneralTableContext,TwiddleGeneralRunContext.graph,
    twiddleGeneralRaw_clean] using h

theorem twiddleGeneralTableDrawing_clean (p : TwiddleP) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) :
    (twiddleGeneralTableDrawing p plan q o).clean=twiddleGeneralTableDrawing p plan q o :=
  twiddleGeneralRaw_clean _ _ _ _ _ _

/-- Exact enclosing optional-stream runner, including both asynchronous layouts. -/
theorem twiddleGeneralTableDrawing_run (p : TwiddleP) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T : ℕ) :
    (twiddleGeneralTableDrawing p plan q o).run ins T=
      twiddleGeneralRunStreams (twiddleGeneralTableContext p plan q o) ins T :=
  twiddleGeneralRaw_run _ _ _

/-- The source-generated table twiddle invokes the original coefficient, mult and convert runners. -/
theorem twiddleGeneralTable_sem (p : TwiddleP) (plan : CoeffGenTablePlan)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize) (hi : 0<p.inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
    (hfan : 0<p.maxFanout) (hfloat : p.floatingPoint=false) (hl : 2≤p.coeffs.length)
    (hp : coeffGenTablePlan (twiddleGeneralCoeffParams p)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array TGStream) :
    Netlist.sem fuel (twiddleGeneral p none) ins T=
      twiddleGeneralRunStreams (twiddleGeneralTableContext p plan q o) ins T := by
  rw [twiddleGeneralTable_generate p plan hn hf hi hc hbp hfan hfloat hl hp q o hq ho]
  exact twiddleGeneralTableDrawing_run _ _ _ _ _ _

/-- The actual library binding available to the enclosing FFT butterfly. -/
theorem twiddleGeneralTable_subSem (p : TwiddleP) (plan : CoeffGenTablePlan)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize) (hi : 0<p.inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
    (hfan : 0<p.maxFanout) (hfloat : p.floatingPoint=false) (hl : 2≤p.coeffs.length)
    (hp : coeffGenTablePlan (twiddleGeneralCoeffParams p)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    subSem (twiddleGeneral p none)=
      .ok (twiddleGeneralRunStreams (twiddleGeneralTableContext p plan q o)) := by
  rw [twiddleGeneralTable_generate p plan hn hf hi hc hbp hfan hfloat hl hp q o hq ho]
  change Except.ok (fun ins T => (twiddleGeneralTableDrawing p plan q o).run ins T) = _
  congr 1
  funext ins T
  exact twiddleGeneralTableDrawing_run _ _ _ _ _ _

end Casper.Blocks
