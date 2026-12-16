/- Actual general twiddle with a source-computed table plan and an explicit
cosine-child interpretation. The enclosing source circuit is unchanged. -/
import CasperLean.Blocks.TwiddleGeneralRunProofs
import CasperLean.Blocks.CoeffGenTablePlanBridge

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source coefficient plan uses the declared cosine child. Multiplication
and conversion retain their actual proved runners. -/
def twiddleGeneralTableResolvedContext (p : TwiddleP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (q : BusConvertQuant) (o : Ovf) : TwiddleGeneralRunContext where
  p := p
  quant := q.code
  overflow := twiddleGeneralOverflowValue o
  coeff := coeffGenTableRunStreams ⟨twiddleGeneralCoeffParams p,plan,override⟩
  mult := fun ins T => busMultTwiddleRunStreams (twiddleGeneralMultCfg p)
    (twiddleGeneralMultLatency p) true (twiddleGeneralMultImpl p) ins T
  convert := fun ins T => busConvertRunStreams
    (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
      (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o)
    p.convLatency true ins T

def twiddleGeneralTableResolvedDrawing (p : TwiddleP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (q : BusConvertQuant) (o : Ovf) : Netlist TW := (twiddleGeneralTableResolvedContext p plan override q o).graph

/-- Source planning preserves the declared cosine interpretation through the
actual coefficient-generator child and its scheduler. -/
theorem twiddleGeneralTableResolved_coeff_subSem (p : TwiddleP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hf : 0<p.FFTSize) (hl : 2≤p.coeffs.length)
    (hp : coeffGenTablePlan (twiddleGeneralCoeffParams p)=.ok plan) :
    subSem (coeffGen (twiddleGeneralCoeffParams p) override) =
      .ok (coeffGenTableRunStreams ⟨twiddleGeneralCoeffParams p,plan,override⟩) := by
  rcases hcs : p.coeffs with _ | ⟨a,cs⟩
  · simp [hcs] at hl
  rcases cs with _ | ⟨b,cs⟩
  · simp [hcs] at hl
  rw [coeffGenTable_generate (twiddleGeneralCoeffParams p) a b cs
    (by simpa [twiddleGeneralCoeffParams] using (Nat.ne_of_gt hf))
    (by simpa [twiddleGeneralCoeffParams] using hcs) override plan hp]
  change Except.ok (fun ins T => (CGTableContext.graph ⟨twiddleGeneralCoeffParams p,plan,override⟩).run ins T) = _
  congr 1
  funext ins T
  exact coeffGenTableDrawing_run ⟨twiddleGeneralCoeffParams p,plan,override⟩ ins T

/-- Actual general-twiddle initializer for any successful source table plan
and declared cosine interpretation. -/
theorem twiddleGeneralTableResolved_generate (p : TwiddleP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize) (hi : 0<p.inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
    (hfan : 0<p.maxFanout) (hfloat : p.floatingPoint=false) (hl : 2≤p.coeffs.length)
    (hp : coeffGenTablePlan (twiddleGeneralCoeffParams p)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o) :
    twiddleGeneral p override=.ok (twiddleGeneralTableResolvedDrawing p plan override q o) := by
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨hn,hi,hc,hbp,hfan⟩
  have hcg := twiddleGeneralTableResolved_coeff_subSem p plan override hf hl hp
  have hbm : subSem (busMult (twiddleGeneralMultParams p)) =
      .ok (fun ins T => busMultTwiddleRunStreams (twiddleGeneralMultCfg p)
        (twiddleGeneralMultLatency p) true (twiddleGeneralMultImpl p) ins T) := by
    rw [twiddleGeneralMultParams_eq]
    exact busMultTwiddle_subSem _ _ true _ hv
  have hq' : twiddleGeneralQuantCode p.quantization=.ok q.code := by simp [hq]
  have ho' : twiddleGeneralOverflowCode p.overflow=.ok (twiddleGeneralOverflowValue o) := by simp [ho]
  have h := twiddleGeneral_generate_resolved p (by omega) (by omega) hfloat override
    _ _ _ hcg hbm q.code (twiddleGeneralOverflowValue o) hq' ho'
    (twiddleGeneralConvert_subSem p hn q o)
  simpa [twiddleGeneralTableResolvedDrawing,twiddleGeneralTableResolvedContext,TwiddleGeneralRunContext.graph,
    twiddleGeneralRaw_clean] using h

theorem twiddleGeneralTableResolvedDrawing_clean (p : TwiddleP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (q : BusConvertQuant) (o : Ovf) :
    (twiddleGeneralTableResolvedDrawing p plan override q o).clean=twiddleGeneralTableResolvedDrawing p plan override q o :=
  twiddleGeneralRaw_clean _ _ _ _ _ _

/-- Exact enclosing optional-stream runner, including both asynchronous layouts. -/
theorem twiddleGeneralTableResolvedDrawing_run (p : TwiddleP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T : ℕ) :
    (twiddleGeneralTableResolvedDrawing p plan override q o).run ins T=
      twiddleGeneralRunStreams (twiddleGeneralTableResolvedContext p plan override q o) ins T :=
  twiddleGeneralRaw_run _ _ _

/-- The source-generated table twiddle invokes the resolved coefficient child
and the original multiplier and converter runners. -/
theorem twiddleGeneralTableResolved_sem (p : TwiddleP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize) (hi : 0<p.inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
    (hfan : 0<p.maxFanout) (hfloat : p.floatingPoint=false) (hl : 2≤p.coeffs.length)
    (hp : coeffGenTablePlan (twiddleGeneralCoeffParams p)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array TGStream) :
    Netlist.sem fuel (twiddleGeneral p override) ins T=
      twiddleGeneralRunStreams (twiddleGeneralTableResolvedContext p plan override q o) ins T := by
  rw [twiddleGeneralTableResolved_generate p plan override hn hf hi hc hbp hfan hfloat hl hp q o hq ho]
  exact twiddleGeneralTableResolvedDrawing_run _ _ _ _ _ _ _

/-- Library binding of the resolved table twiddle for an enclosing butterfly. -/
theorem twiddleGeneralTableResolved_subSem (p : TwiddleP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize) (hi : 0<p.inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
    (hfan : 0<p.maxFanout) (hfloat : p.floatingPoint=false) (hl : 2≤p.coeffs.length)
    (hp : coeffGenTablePlan (twiddleGeneralCoeffParams p)=.ok plan)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    subSem (twiddleGeneral p override)=
      .ok (twiddleGeneralRunStreams (twiddleGeneralTableResolvedContext p plan override q o)) := by
  rw [twiddleGeneralTableResolved_generate p plan override hn hf hi hc hbp hfan hfloat hl hp q o hq ho]
  change Except.ok (fun ins T => (twiddleGeneralTableResolvedDrawing p plan override q o).run ins T) = _
  congr 1
  funext ins T
  exact twiddleGeneralTableResolvedDrawing_run _ _ _ _ _ _ _

end Casper.Blocks
