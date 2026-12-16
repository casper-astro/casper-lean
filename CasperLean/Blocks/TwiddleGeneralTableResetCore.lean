/- Stream transport after the actual general-twiddle coefficient child. -/
import CasperLean.Blocks.TwiddleGeneralTableProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- All downstream nodes are actual library calls; their ambient input array is
irrelevant once their wired source streams agree. -/
theorem tgtRun_afterCoeff_congr (c : TwiddleGeneralRunContext) (ins ins' : Array TGStream) (T : ℕ)
    (h : tgCoeff c ins T=tgCoeff c ins' T) :
    twiddleGeneralRunStreams c ins T=twiddleGeneralRunStreams c ins' T := by
  have he : tgExpand c ins T=tgExpand c ins' T := by
    unfold tgExpand
    rw [h]
    cases ha : c.p.async <;>
      simp [tgExpandPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,runBlockStreams]
  have hm : tgMult c ins T=tgMult c ins' T := by
    unfold tgMult
    rw [h,he]
    cases ha : c.p.async <;>
      simp [tgMultPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,runBlockStreams]
  have hv : tgConvert c ins T=tgConvert c ins' T := by
    unfold tgConvert
    rw [hm]
    cases ha : c.p.async <;>
      simp [tgConvertPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,runBlockStreams]
  have ho : tgExpand1 c ins T=tgExpand1 c ins' T := by
    unfold tgExpand1
    rw [hv]
    cases ha : c.p.async <;>
      simp [tgExpand1Prim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,runBlockStreams]
  simp only [twiddleGeneralRunStreams,hv,ho]

/-- The source frame is a finite, exact-length bus_create stream. -/
theorem tgtCreate_stream_size (c : TwiddleGeneralRunContext) (ha : c.p.async=false)
    (ins : Array TGStream) (T : ℕ) : (tgAt (tgCreate c ins T) T 0).size=T+1 := by
  simp [tgAt,tgCreate,tgCreatePrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,runBlockStreams]
  change ((sem 64 (busCreate (3:ℕ)) #[tgInput ins T 1,tgInput ins T 2,tgInput ins T 0] T)[0]?.getD
    (Array.replicate (T+1) none)).size=T+1
  rw [busCreate_sem 3 (by omega)]
  change ((List.range (T+1)).toArray.map _).size=T+1
  simp

/-- Packing erases the reset tag, while retaining its width and raw bits. -/
theorem tgtCreate_retag (c : TwiddleGeneralRunContext) (ha : c.p.async=false)
    (ins ins' : Array TGStream) (T : ℕ) (a b s s' : ℕ → TV)
    (ha0 : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none=some (a t))
    (ha1 : ∀ t ≤ T, (ins'[0]?.bind (·[t]?)).getD none=some (a t))
    (hb0 : ∀ t ≤ T, (ins[1]?.bind (·[t]?)).getD none=some (b t))
    (hb1 : ∀ t ≤ T, (ins'[1]?.bind (·[t]?)).getD none=some (b t))
    (hs0 : ∀ t ≤ T, (ins[2]?.bind (·[t]?)).getD none=some (s t))
    (hs1 : ∀ t ≤ T, (ins'[2]?.bind (·[t]?)).getD none=some (s' t))
    (hw : ∀ t ≤ T, (s t).ty.w=(s' t).ty.w)
    (hbits : ∀ t ≤ T, (s t).bits=(s' t).bits) :
    tgAt (tgCreate c ins T) T 0=tgAt (tgCreate c ins' T) T 0 := by
  have hsize0 := tgtCreate_stream_size c ha ins T
  have hsize1 := tgtCreate_stream_size c ha ins' T
  apply Array.ext (hsize0.trans hsize1.symm)
  intro t ht0 ht1
  have ht : t ≤ T := by omega
  have h0 := tgCreate_value c ins T t (a t) (b t) (s t) ⟨{w:=1},0⟩ ht
    (ha0 t ht) (hb0 t ht) (hs0 t ht) (by simp [ha])
  have h1 := tgCreate_value c ins' T t (a t) (b t) (s' t) ⟨{w:=1},0⟩ ht
    (ha1 t ht) (hb1 t ht) (hs1 t ht) (by simp [ha])
  have he : (tgAt (tgCreate c ins T) T 0)[t]?.getD none=
      (tgAt (tgCreate c ins' T) T 0)[t]?.getD none := by
    rw [h0,h1]
    simp only [ha,Bool.false_eq_true,↓reduceIte,List.append_nil,hw t ht,hbits t ht]
  simpa [ht0,ht1] using he

end Casper.Blocks
