/- Actual distributed stage data delays and full-precision mux commutation. -/
import CasperLean.Blocks.FftStageNSyncDistPrimitives

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdFront (p : FftStageNP) (x : ℕ → ℕ) : ℕ → ℕ := delayed (fftStageNFanLatency p) 0 x

def fsdFirstDelay (p : FftStageNP) (y : ℕ → ℕ) : ℕ → ℕ :=
  delayed (fftStageNDepth p) 0 (fun s => fsdFront p y s % 2^(fsdPackedWidth p))

def fsdMuxBits (p : FftStageNP) (swap : Bool) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  delayed (fftStageNMuxLatency p) 0 (fun s =>
    if fsdSelect p rst s=0 then (if swap then fsdFirstDelay p y s else fsdFront p x s)
    else (if swap then fsdFront p x s else fsdFirstDelay p y s))

def fsdDataB (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  delayed (fftStageNFanLatency p) 0 (fsdMuxBits p true x y rst)

def fsdDataA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  delayed (fftStageNDepth p) 0 (fun s =>
    delayed (fftStageNFanLatency p) 0 (fsdMuxBits p false x y rst) s % 2^(fsdPackedWidth p))

/-- The actual complex bus_delay child masks each packed word and erases tags. -/
theorem fsdBusDelay_value (p : FftStageNP) (ha : p.async=false) (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (ins : Array FSDStream) (T : ℕ) (src : FSDStream) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w=fsdPackedWidth p) (hx : ∀ s ≤ T, src[s]?.getD none=some ⟨ty,x s⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((fsdStep (fftStageNSyncDistResolved p) ins T .delay0 [src])[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},delayed (fftStageNDepth p) 0 (fun s => x s%2^(fsdPackedWidth p)) t⟩ := by
  have hp : fftStageNDelayParams p=busDelayComplexParams (List.replicate p.nInputs p.inputBitWidth)
      (fftStageNDepth p) false true := by
    simp only [fftStageNDelayParams,busDelayComplexParams,busDelaySyncParams,ha]
    congr 1
    induction p.nInputs with
    | zero => rfl
    | succ n ih => simpa only [List.bind_eq_flatMap,List.pure_def,List.replicate_succ,List.map_cons,List.flatMap_cons,List.singleton_append] using congrArg (List.cons (p.inputBitWidth : ℤ)) ih
  have hsum : (busDelayComplexWidths (List.replicate p.nInputs p.inputBitWidth)).sum=fsdPackedWidth p := by
    simp [busDelayComplexWidths,fsdPackedWidth]
    ring
  have h := busDelayComplex_sem_value (List.replicate p.nInputs p.inputBitWidth) (fftStageNDepth p) false true
    (by simpa) (by intro w hm; simpa using (List.mem_replicate.mp hm).2 ▸ hw) 64 T t #[src] ty x ht
    (by simpa [hsum] using hwidth) (by intro s hs; simpa using hx s hs)
  unfold fsdStep
  simp only [fsdPrim,fftStageNSyncDistResolved]
  rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega),hp]
  simpa [busDelayRunOutput,hsum] using h

/-- First real bus_delay after the source's input fanout register. -/
theorem fsdDelay0_value (p : FftStageNP) (ha : p.async=false) (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (ins : Array FSDStream) (T : ℕ) (y : ℕ → ℕ)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((fsdDelay0 (fftStageNSyncDistResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsdFirstDelay p y t⟩ := by
  apply fsdBusDelay_value p ha hn hw ins T _ {w:=fsdPackedWidth p} (fsdFront p y) rfl _ t ht
  intro s hs
  simpa only [fsdAt_sample,fftStageNSyncDistResolved,fsdFront] using fsdDin2_value (fftStageNSyncDistResolved p) ins T _ y hy s hs

/-- Actual registered mux for same-tag inputs; all three current samples and
all relevant earlier samples must be present, exactly as the runner requires. -/
theorem fsdMux_run_value (ins : Array FSDStream) (T L : ℕ) (sel left right : FSDStream)
    (ty : Ty) (s x y : ℕ → ℕ)
    (hs : ∀ u ≤ T, sel[u]?.getD none=some ⟨{w:=1},s u⟩)
    (hx : ∀ u ≤ T, left[u]?.getD none=some ⟨ty,x u⟩)
    (hy : ∀ u ≤ T, right[u]?.getD none=some ⟨ty,y u⟩)
    (hfit : ∀ u ≤ T, s u<2) (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T (.mux 2 L) [sel,left,right])[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed L 0 (fun u => if s u=0 then x u else y u) t⟩ := by
  exact run_comb_delayed ins T (.mux 2 L) [sel,left,right] rfl rfl (by intro n h; cases h)
    (fun u => [⟨{w:=1},s u⟩,⟨ty,x u⟩,⟨ty,y u⟩]) ty _
    (by intro u hu; simp [hs u hu,hx u hu,hy u hu])
    (fun u hu => fsdMux_sameTy L ty (s u) (x u) (y u) (hfit u hu)) t ht

section Data
variable (p : FftStageNP) (ha : p.async=false) (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
  (ins : Array FSDStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
  (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
  (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
  (hr : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
include ha hn hw hx hy hr

/-- Mux1 selects front A or the delayed B using the actual counter MSB. -/
theorem fsdMux1_value (t : ℕ) (ht : t ≤ T) :
    ((fsdMux1 (fftStageNSyncDistResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsdMuxBits p false x y rst t⟩ := by
  apply fsdMux_run_value ins T _ _ _ _ _ (fsdSelect p rst) (fsdFront p x) (fsdFirstDelay p y)
  · intro s hs
    simpa only [fsdAt_sample,fftStageNSyncDistResolved] using fsdSlice1_value (fftStageNSyncDistResolved p) ins T rst hr s hs
  · intro s hs
    simpa only [fsdAt_sample,fftStageNSyncDistResolved,fsdFront] using fsdDin0_value (fftStageNSyncDistResolved p) ins T _ x hx s hs
  · intro s hs
    simpa only [fsdAt_sample] using fsdDelay0_value p ha hn hw ins T y hy s hs
  · intro s _
    exact fsdSelect_lt p rst s
  · exact ht

/-- Mux0 uses the opposite physical data input ordering. -/
theorem fsdMux0_value (t : ℕ) (ht : t ≤ T) :
    ((fsdMux0 (fftStageNSyncDistResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsdMuxBits p true x y rst t⟩ := by
  apply fsdMux_run_value ins T _ _ _ _ _ (fsdSelect p rst) (fsdFirstDelay p y) (fsdFront p x)
  · intro s hs
    simpa only [fsdAt_sample,fftStageNSyncDistResolved] using fsdSlice1_value (fftStageNSyncDistResolved p) ins T rst hr s hs
  · intro s hs
    simpa only [fsdAt_sample] using fsdDelay0_value p ha hn hw ins T y hy s hs
  · intro s hs
    simpa only [fsdAt_sample,fftStageNSyncDistResolved,fsdFront] using fsdDin0_value (fftStageNSyncDistResolved p) ins T _ x hx s hs
  · intro s _
    exact fsdSelect_lt p rst s
  · exact ht

/-- Butterfly B after the original mux0 fanout register. -/
theorem fsdDmux0_value (t : ℕ) (ht : t ≤ T) :
    ((fsdDmux0 (fftStageNSyncDistResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsdDataB p x y rst t⟩ := by
  apply cosinRunDelay_value ins T _ true _ _ (fsdMuxBits p true x y rst) _ t ht
  intro s hs
  simpa only [fsdAt_sample] using fsdMux0_value p ha hn hw ins T x y rst hx hy hr s hs

theorem fsdDmux1_value (t : ℕ) (ht : t ≤ T) :
    ((fsdDmux1 (fftStageNSyncDistResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},delayed (fftStageNFanLatency p) 0 (fsdMuxBits p false x y rst) t⟩ := by
  apply cosinRunDelay_value ins T _ true _ _ (fsdMuxBits p false x y rst) _ t ht
  intro s hs
  simpa only [fsdAt_sample] using fsdMux1_value p ha hn hw ins T x y rst hx hy hr s hs

/-- Butterfly A traverses the second actual distributed bus-delay child. -/
theorem fsdDelay1_value (t : ℕ) (ht : t ≤ T) :
    ((fsdDelay1 (fftStageNSyncDistResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsdDataA p x y rst t⟩ := by
  apply fsdBusDelay_value p ha hn hw ins T _ {w:=fsdPackedWidth p}
    (delayed (fftStageNFanLatency p) 0 (fsdMuxBits p false x y rst)) rfl _ t ht
  intro s hs
  simpa only [fsdAt_sample] using fsdDmux1_value p ha hn hw ins T x y rst hx hy hr s hs

end Data
end Casper.Blocks
