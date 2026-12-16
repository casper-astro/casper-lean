/- Late natural-bin behavior of the actual outer source-bound unscrambler. -/
import CasperLean.Blocks.FftBiplexCoreSourceStreams
import CasperLean.Blocks.BiplexCplxUnscramblerFinalHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Exact physical inputs to the source wrapper's unchanged unscrambler. -/
def fbsUnscrInputs (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T : ℕ) : Array FbrStream :=
  let c := fbsCore p core ins T
  ([fbrAt c T 1,fbrAt c T 2,fbrAt c T 0] ++
    if p.async then [fbrAt c T 4] else []).toArray

theorem fbsUnscrInputs_sample (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T q t : ℕ) (hq : q<3) :
    ((fbsUnscrInputs p core ins T)[q]?.bind (·[t]?)).getD none =
      ((fbrAt (fbsCore p core ins T) T (if q=2 then 0 else q+1))[t]?).getD none := by
  interval_cases q <;> simp [fbsUnscrInputs]

/-- Every actual outer unscrambler sample is a sample of its original nested
generated child, with the source-bound core outputs wired in their real order. -/
theorem fbsUnscrambler_child_sample (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream)
    (T port t : ℕ) (hp : port<3) :
    ((fbrAt (fbsUnscrambler p core ins T) T port)[t]?).getD none=
      ((Netlist.sem 64 (biplexCplxUnscrambler (fftBiplexUnscramblerParams p))
        (fbsUnscrInputs p core ins T) T)[port]?.bind (·[t]?)).getD none := by
  rw [fbrAt,run_sample_default]
  unfold fbsUnscrambler fftBiplexUnscramblerPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by cases p.async <;> simp <;> omega)]
  rfl

/-- The actual source-bound core feeds the unchanged physical unscrambler.
Given typed values of that real core on the finite prefix and its genuine
late marker, the output uses the original natural-bin source index. -/
theorem fbsUnscrambler_index_history (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode))
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array FbrStream) (T marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hA : ∀ s≤T, ((fbrAt (fbsCore p core ins T) T 1)[s]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (p.FFTSize+1))},x s⟩)
    (hB : ∀ s≤T, ((fbrAt (fbsCore p core ins T) T 2)[s]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (p.FFTSize+1))},y s⟩)
    (hS : ∀ s≤T, ((fbrAt (fbsCore p core ins T) T 0)[s]?).getD none=
      some (syncTV (rst s)))
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (out : Bool)
    (ht : bcuOutputFrameStart (fftBiplexUnscramblerParams p) marker+
      frame*2^p.FFTSize+j.val≤T) :
    let u := fftBiplexUnscramblerParams p
    ((fbrAt (fbsUnscrambler p core ins T) T (if out then 1 else 0))[
      bcuOutputFrameStart u marker+frame*2^p.FFTSize+j.val]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (p.FFTSize+1))},
        bcuInputFrame u marker frame x y
          (2^(p.FFTSize-1)*(if out then 1 else 0)+reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1)))
          (j.val/2^(p.FFTSize-1))⟩ := by
  let u := fftBiplexUnscramblerParams p
  let ty : Ty := {w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (p.FFTSize+1))}
  have hS' : ∀ s≤T, ((fbsUnscrInputs p core ins T)[2]?.bind (·[s]?)).getD none=
      some (syncTV (rst s)) := by
    intro s hs
    rw [fbsUnscrInputs_sample p core ins T 2 s (by omega)]
    exact hS s hs
  have hA' : ∀ s≤T, ((fbsUnscrInputs p core ins T)[0]?.bind (·[s]?)).getD none=
      some ⟨ty,x s⟩ := by
    intro s hs
    rw [fbsUnscrInputs_sample p core ins T 0 s (by omega)]
    exact hA s hs
  have hB' : ∀ s≤T, ((fbsUnscrInputs p core ins T)[1]?.bind (·[s]?)).getD none=
      some ⟨ty,y s⟩ := by
    intro s hs
    rw [fbsUnscrInputs_sample p core ins T 1 s (by omega)]
    exact hB s hs
  have hNat := biplexCplxUnscrambler_sem_index_history u
    (by simpa [u,fftBiplexUnscramblerParams] using hn)
    (by simpa [u,fftBiplexUnscramblerParams] using ha)
    (by simpa [u,fftBiplexUnscramblerParams] using he) 64
    (fbsUnscrInputs p core ins T) T marker frame j ty rst x y
    hS' hA' hB' hr out (by simpa [u,fftBiplexUnscramblerParams] using ht)
  dsimp only
  rw [fbsUnscrambler_child_sample p core ins T (if out then 1 else 0) _
    (by cases out <;> decide)]
  simpa [u,ty,fftBiplexUnscramblerParams] using hNat

/-- The actual outer source-bound unscrambler emits the late physical marker
after both reorder and barrel sync registers. Earlier output pulses remain
unrestricted and the original core's Boolean tag is retained. -/
theorem fbsUnscrambler_sync_history (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode))
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array FbrStream) (T marker t : ℕ)
    (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hA : ∀ s≤T, ((fbrAt (fbsCore p core ins T) T 1)[s]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (p.FFTSize+1))},x s⟩)
    (hB : ∀ s≤T, ((fbrAt (fbsCore p core ins T) T 2)[s]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (p.FFTSize+1))},y s⟩)
    (hS : ∀ s≤T, ((fbrAt (fbsCore p core ins T) T 0)[s]?).getD none=
      some (syncTV (rst s)))
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (hm : bcuReorderMarker (fftBiplexUnscramblerParams p) marker+1≤t) (ht : t≤T) :
    ((fbrAt (fbsUnscrambler p core ins T) T 2)[t]?).getD none=
      some (syncTV (syncImpulse
        (bcuReorderMarker (fftBiplexUnscramblerParams p) marker+1) t)) := by
  let u := fftBiplexUnscramblerParams p
  let ty : Ty := {w:=fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) (p.FFTSize+1))}
  have hS' : ∀ s≤T, ((fbsUnscrInputs p core ins T)[2]?.bind (·[s]?)).getD none=
      some (syncTV (rst s)) := by
    intro s hs
    rw [fbsUnscrInputs_sample p core ins T 2 s (by omega)]
    exact hS s hs
  have hA' : ∀ s≤T, ((fbsUnscrInputs p core ins T)[0]?.bind (·[s]?)).getD none=
      some ⟨ty,x s⟩ := by
    intro s hs
    rw [fbsUnscrInputs_sample p core ins T 0 s (by omega)]
    exact hA s hs
  have hB' : ∀ s≤T, ((fbsUnscrInputs p core ins T)[1]?.bind (·[s]?)).getD none=
      some ⟨ty,y s⟩ := by
    intro s hs
    rw [fbsUnscrInputs_sample p core ins T 1 s (by omega)]
    exact hB s hs
  have hSync := biplexCplxUnscrambler_sem_sync_history u
    (by simpa [u,fftBiplexUnscramblerParams] using hn)
    (by simpa [u,fftBiplexUnscramblerParams] using ha)
    (by simpa [u,fftBiplexUnscramblerParams] using he) 64
    (fbsUnscrInputs p core ins T) T marker ty rst x y hS' hA' hB' hr t
    (by simpa [u,fftBiplexUnscramblerParams] using hm) ht
  rw [fbsUnscrambler_child_sample p core ins T 2 t (by omega)]
  simpa [u,ty,fftBiplexUnscramblerParams] using hSync

end Casper.Blocks
