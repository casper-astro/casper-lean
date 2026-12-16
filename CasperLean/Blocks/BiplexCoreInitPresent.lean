/- Actual initialized parent output prefixes, including arbitrary startup. -/
import CasperLean.Blocks.BiplexCoreInitOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- All three actual parent output streams are present with their exact source
tags at every finite-prefix cycle. Their values are the extracted real final
stage signals; no startup sync/data equality or initializer restriction is
imposed. -/
theorem biplexCoreInit_sem_present (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst) (G : BiplexCoreSyncShiftDomain p tyShift)
    (t : ℕ) (ht : t≤T) :
    let sig := bciSignals p words inits ins T x y rst p.FFTSize
    ((Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (sig.sync t)) ∧
    ((Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},sig.a t⟩ ∧
    ((Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},sig.b t⟩ := by
  have hn : 1≤p.FFTSize := by have := d.source.fft_min; omega
  have hd := bciStageOutputs_data_values p words inits d q o hq ho ins T tyShift x y shift rst H G
    p.FFTSize t hn (Nat.le_refl _) ht
  have hs := bciStageOutputs_sync_value p words inits d q o hq ho ins T tyShift x y shift rst H G
    p.FFTSize t hn (Nat.le_refl _) ht
  dsimp only at hd hs ⊢
  rw [biplexCoreInitRaw_sem p words inits d q o hq ho fuel ins T]
  constructor
  · simpa [fsdAt_sample] using hs
  · constructor
    · simpa [fsdAt_sample] using hd.1
    · simpa [fsdAt_sample] using hd.2

end Casper.Blocks
