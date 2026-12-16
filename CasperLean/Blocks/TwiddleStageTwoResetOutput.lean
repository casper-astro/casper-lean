/- Typed stage-two rotation with the Boolean reset emitted by the FFT stage. -/
import CasperLean.Blocks.TwiddleStageTwoResetStreams
import CasperLean.Blocks.SyncDelayProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Retain both optional data prefixes and normalize only the synchronous reset. -/
def twiddleStageTwoResetInputs (ins : Array (Array (Option TV))) (T : ℕ)
    (rst : ℕ → Bool) : Array (Array (Option TV)) :=
  #[twiddleStageTwoRunInput ins T 0,twiddleStageTwoRunInput ins T 1,
    (List.range (T+1)).toArray.map (fun s => some (twiddleStageTwoControl (rst s)))]

theorem twiddleStageTwoResetInputs_data (ins : Array (Array (Option TV))) (T : ℕ)
    (rst : ℕ → Bool) (k s : ℕ) (hk : k<2) (hs : s≤T) :
    ((twiddleStageTwoResetInputs ins T rst)[k]?.bind (·[s]?)).getD none =
      (ins[k]?.bind (·[s]?)).getD none := by
  interval_cases k <;> simp [twiddleStageTwoResetInputs,twiddleStageTwoRunInput,show s<T+1 by omega]

theorem twiddleStageTwoResetInputs_data_stream (ins : Array (Array (Option TV))) (T : ℕ)
    (rst : ℕ → Bool) (k : ℕ) (hk : k<2) :
    twiddleStageTwoRunInput (twiddleStageTwoResetInputs ins T rst) T k =
      twiddleStageTwoRunInput ins T k := by
  apply Array.ext
  · simp [twiddleStageTwoRunInput]
  · intro s hs hs'
    have hst : s≤T := by simpa [twiddleStageTwoRunInput] using hs
    simpa only [twiddleStageTwoRunInput,Array.getElem_map,List.getElem_toArray,List.getElem_range] using
      twiddleStageTwoResetInputs_data ins T rst k s hk hst

theorem twiddleStageTwoResetInputs_reset (ins : Array (Array (Option TV))) (T : ℕ)
    (rst : ℕ → Bool) (s : ℕ) (hs : s≤T) :
    ((twiddleStageTwoResetInputs ins T rst)[2]?.bind (·[s]?)).getD none =
      some (twiddleStageTwoControl (rst s)) := by
  simp [twiddleStageTwoResetInputs,show s<T+1 by omega]

/-- The source stage-two data contract accepts any present reset encoding with the
specified low bit. Data is proved through the actual runner congruence. -/
theorem twiddleStageTwo_sem_data_reset_value (p : TwiddleP) (ha : p.async=false)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
    (hfft : 2≤p.FFTSize) (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (rst : ℕ → Bool)
    (hr : ∀ s≤T, twiddleStageTwoResetBit ((ins[2]?.bind (·[s]?)).getD none) =
      some (if rst s then 1 else 0))
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (twiddleStage2 p) ins T)[1]?.bind (·[t]?)).getD none =
      some (twiddleStageTwoData p x rst (fun _ => false) t) := by
  let ins' := twiddleStageTwoResetInputs ins T rst
  have heq := twiddleStageTwo_sem_sync_reset_data_congr p ha (by omega) hf hm hl ins ins' fuel T
    (twiddleStageTwoResetInputs_data_stream ins T rst 0 (by omega)).symm
    (twiddleStageTwoResetInputs_data_stream ins T rst 1 (by omega)).symm
    (by
      intro s hs
      rw [show (ins'[2]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)) from
        twiddleStageTwoResetInputs_reset ins T rst s hs,hr s hs]
      cases rst s <;> simp [twiddleStageTwoResetBit,twiddleStageTwoControl]) 1 (by omega)
  rw [heq]
  apply twiddleStageTwo_sem_data_value p hn hw hbp hfft ins' T ty x hwidth
  · intro s hs
    rw [twiddleStageTwoResetInputs_data ins T rst 1 s (by omega) hs]
    exact hx s hs
  · exact twiddleStageTwoResetInputs_reset ins T rst
  · simp [ha]
  · exact hf
  · exact hm
  · exact hl
  · exact ht

/-- Actual stage-two rotation driven by the Boolean-tagged sync-delay output. -/
theorem twiddleStageTwo_sem_data_syncTV (p : TwiddleP) (ha : p.async=false)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (hbp : p.binPtIn≤p.inputBitWidth)
    (hfft : 2≤p.FFTSize) (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (rst : ℕ → Bool)
    (hr : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some (syncTV (rst s)))
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (twiddleStage2 p) ins T)[1]?.bind (·[t]?)).getD none =
      some (twiddleStageTwoData p x rst (fun _ => false) t) := by
  apply twiddleStageTwo_sem_data_reset_value p ha hn hw hbp hfft hf hm hl ins T ty x hwidth hx rst
    (fun s hs => ?_) fuel t ht
  rw [hr s hs]
  cases rst s <;> simp [twiddleStageTwoResetBit,syncTV]

/-- Sync keeps its real Boolean type and ordinary clock delay; the data reset
congruence does not replace the physical sync stream with an unsigned word. -/
theorem twiddleStageTwo_sem_sync_syncTV (p : TwiddleP)
    (hn : p.nInputs≠0) (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (ins : Array (Array (Option TV))) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some (syncTV (rst s)))
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (twiddleStage2 p) ins T)[2]?.bind (·[t]?)).getD none =
      some (syncTV (delayed (twiddleStageTwoLatency p) false rst t)) := by
  have h := twiddleStageTwo_sem_sync_value p hn hf hm hl fuel T ins {w:=1,bool:=true}
    (fun s => if rst s then 1 else 0) hr t ht
  by_cases hL : twiddleStageTwoLatency p≤t <;> simpa [syncTV,delayed,hL] using h

end Casper.Blocks
