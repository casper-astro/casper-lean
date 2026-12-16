/- Typed arithmetic adapter for the original adder_tree node streams. -/
import CasperLean.Blocks.AdderTreeRunArithmetic
import CasperLean.Blocks.AdderTreeRunEquations

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The first physical output stream of the actual compiled node. -/
def adderTreeRunNodeStream (N L : ℕ) (first : Bool) (impl : String)
    (ins : Array ATRStream) (T : ℕ) (v : AddV) : ATRStream :=
  (adderTreeRunNode N L first impl ins T v)[0]?.getD (Array.replicate (T+1) none)

theorem adderTreeRunNodeStream_sample (N L : ℕ) (first : Bool) (impl : String)
    (ins : Array ATRStream) (T t : ℕ) (v : AddV) :
    (adderTreeRunNodeStream N L first impl ins T v)[t]?.getD none =
      ((adderTreeRunNode N L first impl ins T v)[0]?.bind (·[t]?)).getD none := by
  exact run_sample_default _ 0 T t

/-- The actual compiled vertex equations imply the local arithmetic laws.
The ordering and source-presence premises are structural facts of the drawing,
discharged by the generated runner's graph certificate. -/
theorem adderTreeRunNode_laws_of_order (N L : ℕ) (first : Bool) (impl : String)
    (ins : Array ATRStream) (T : ℕ)
    (horder : ∀ i < (adderTreeDrawing N L first impl).blocks.length,
      ∀ j < (runPrim (adderTreeDrawing N L first impl) i).arity, ∀ s q,
      ((runDrivers (adderTreeDrawing N L first impl))[i]!)[j]?.getD none = some (s,q) →
        adderTreeRunOrder N L first impl s < adderTreeRunOrder N L first impl i)
    (hsrc : ∀ b a dp q,
      (adderTreeDrawing N L first impl).driver b dp = some (a,q) →
        ∃ p, (adderTreeDrawing N L first impl).prim a = some p) :
    AdderTreeNodeRunLaws (adderTreeDrawing N L first impl) ins T
      (adderTreeRunNodeStream N L first impl ins T) := by
  constructor
  · intro b a c lat beh hw hp ha hc t ht
    have he := atrVertexStreams_equation (adderTreeDrawing N L first impl) ins T
      (adderTreeRunOrder N L first impl) horder b (.addTree lat beh hw) hp [a,c]
      (by simp [Prim.arity])
      (by
        intro j hj
        have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
        rcases hj' with rfl | rfl
        · simpa using ha
        · simpa using hc)
      (by
        intro s hs
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with hs | hs
        · rw [hs]
          exact hsrc b a 1 1 ha
        · rw [hs]
          exact hsrc b c 2 1 hc)
    rw [adderTreeRunNodeStream_sample]
    change ((atrVertexStreams (adderTreeDrawing N L first impl) ins T
      (adderTreeRunOrder N L first impl) b)[0]?.bind (·[t]?)).getD none = _
    rw [he]
    rfl
  · intro b a lat reg hp ha t ht
    have he := atrVertexStreams_equation (adderTreeDrawing N L first impl) ins T
      (adderTreeRunOrder N L first impl) horder b (.delay lat reg) hp [a]
      (by simp [Prim.arity])
      (by
        intro j hj
        have hj' : j = 0 := by simp at hj; omega
        subst j
        simpa using ha)
      (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst s
        exact hsrc b a 1 1 ha)
    rw [adderTreeRunNodeStream_sample]
    change ((atrVertexStreams (adderTreeDrawing N L first impl) ins T
      (adderTreeRunOrder N L first impl) b)[0]?.bind (·[t]?)).getD none = _
    rw [he]
    rfl

end Casper.Blocks
