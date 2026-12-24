/- A resolved zero source image identifies the actual initialized bank graph
with the existing zero RAM graph. This is an equality of actual semantics for
all optional streams, not a post-washout or desired-delay replacement. -/
import CasperLean.Blocks.BusSinglePortRamPackZero
import CasperLean.Blocks.BusSinglePortRamSourcePlanBridge
import CasperLean.Blocks.ReorderRunOrder2InitMemCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Zero physical initialization makes the actual initialized RAM fold equal
the existing synchronous zero RAM, including missing inputs and varying types. -/
theorem spramInitSem_resolved_zero (depth L : ℕ) (init : Ty → List ℕ)
    (hz : ∀ ty k, k<depth → (init ty).getD k 0=0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    spramInitSem depth L init ins T=spramSem depth L false ins T := by
  have hm (ty : Ty) : (Array.range depth).map (fun k => (init ty).getD k 0)=Array.replicate depth 0 := by
    apply Array.ext
    · simp
    · intro i hi hi'
      simp only [Array.size_map,Array.size_range] at hi
      simpa using hz ty i hi
  have fold (n : ℕ) :
      (List.range n).foldl (fun st t => rdoInitStep depth ins t st)
        (Array.replicate depth 0, #[]) =
      ((spramState depth false ins n).1, (Array.range n).map (spramRead depth false ins)) := by
    induction n with
    | zero => simp [spramState]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Array.range_succ, Array.map_append, Array.map_singleton, Array.append_singleton]
      simp only [spramRead, spramState, rdoInitStep, spramAdvance, spramEnabled_no_en, ↓reduceIte]
      cases spramInput ins 0 n <;> cases spramInput ins 1 n <;> cases spramInput ins 2 n <;> rfl
  rw [spramSem_no_en_trace]
  simp only [spramInitSem, hm]
  apply congrArg (fun a : Array (Option TV) => #[a])
  apply Array.map_congr_left
  intro t ht
  have ht' : t < T+1 := by simpa using ht
  change (if t < L then some ⟨spramInitialTy ins,0⟩ else
    ((List.range (T+1)).foldl (fun st u => rdoInitStep depth ins u st)
      (Array.replicate depth 0, #[])).2.getD (t-L) none) = _
  rw [fold]
  simp [Array.getD_eq_getD_getElem?, show t-L < T+1 by omega, spramRead]

/-- Every actual initialized child primitive is the original zero child when
its physical memory image is zero. The source metadata remains unchanged. -/
theorem busSpramInitRaw_resolved_zero (p : BusSinglePortRamZeroP) (word : ℕ)
    (ha : p.async=false) (init : ℕ → Ty → List ℕ)
    (hz : ∀ i ty k, k<p.depth → (init i ty).getD k 0=0) :
    busSpramInitRaw p word init=busSpramZeroRaw p word := by
  have hm (i : ℕ) : spramInitSem p.depth p.bramLatency (init i)=spramSem p.depth p.bramLatency false := by
    funext ins T
    exact spramInitSem_resolved_zero _ _ _ (hz i) ins T
  have hp (key : BSR) : busSpramInitPrim p word init key=busSpramZeroPrim p word key := by
    cases key <;> simp [busSpramInitPrim,busSpramInitRam,busSpramZeroPrim,busSpramZeroRam,ha,hm]
  simp only [busSpramInitRaw,busSpramZeroRaw,hp]

/-- The actual bank-column UserData binding supplies zero to the RAM fold. -/
theorem busSpramUserDataRaw_resolved_zero (p : BusSinglePortRamZeroP) (word : ℕ)
    (ha : p.async=false) (image : BusSpramResolvedImage p word)
    (hz : ∀ r i, image.words r i=0) :
    busSpramUserDataRaw p word image=busSpramZeroRaw p word := by
  rw [busSpramUserDataRaw_eq]
  apply busSpramInitRaw_resolved_zero p word ha
  intro i ty k hk
  simp only [busSpramResolvedInit,busSpramResolvedUserData]
  split
  · simp [hz,List.getD]
  · simp

/-- Source output rows, bank widths and zero payload yield precisely the
existing cleaned zero drawing at the same selected width. -/
theorem busSpramSourceSuffix_resolved_zero (p : BusSinglePortRamZeroP) (word : ℕ)
    (ha : p.async=false) (out : BusSpramTranslationOutput)
    (hc : out.columns=busSpramZeroCount p word) (hr : out.rows=p.depth)
    (hn : 0<out.columns) (hz : ∀ r i, out.words r i=0) :
    busSpramSourceSuffix p word out hc=.ok (busSpramZeroRaw p word) := by
  have hp : busSpramSuffixParams p out=p := by simp [busSpramSuffixParams,hr]
  unfold busSpramSourceSuffix
  rw [busSpramUserDataRaw_resolved_zero _ word (by simp [busSpramSuffixParams,ha]) _ (by
    intro r i
    exact hz _ _),hp,busSpramZeroRaw_clean p word (by omega)]

/-- Complete matched-vector layout and resolved zero payload identify the
actual source continuation with the frozen zero generator. The selected width
is derived from the original loop, not added as a premise. -/
theorem busSpramSourceResolved_resolved_zero (p : BusSinglePortRamZeroP)
    (ha : p.async=false) (legal : BusSpramZeroValid p)
    (translate : BusSpramTranslator) (hb : 0<busSpramZeroBits p)
    (hshape : BusSpramTranslatorShape translate (busSpramZeroBits p))
    (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout p.depth p.optimization translate=.ok final)
    (hr : (busSpramSourceFinalOutput final).rows=p.depth)
    (hz : ∀ r i, (busSpramSourceFinalOutput final).words r i=0) :
    busSpramSourceResolved p ha translate hb legal.capacity hshape=busSinglePortRamZero p := by
  have spec := busSpramSourceFinalOutput_spec p.depth _ p.optimization translate hb legal.capacity hshape final h
  rw [busSpramSourceResolved_success p ha translate hb legal.capacity hshape final h,
    busSpramSourceSuffix_resolved_zero p final.word ha _ spec.2.2.1 hr spec.2.2.2.1 hz]
  exact (busSinglePortRamZero_generate p legal final.word
    (busSpramSourceLayout_selected p.depth _ p.optimization translate hb legal.capacity hshape final h)).symm

end Casper.Blocks
