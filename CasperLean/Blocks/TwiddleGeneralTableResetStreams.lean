/- Actual synchronous table twiddle is insensitive to reset control metadata. -/
import CasperLean.Blocks.TwiddleGeneralTableResetCore
import CasperLean.Blocks.CoeffGenTableResetStreams
import CasperLean.Blocks.SyncDelayProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Retagging only a present reset field preserves both source framing and
counter parity. Every downstream child is the original actual runner. -/
theorem tgtTableRun_retag (p : TwiddleP) (ha : p.async=false) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Casper.Fixed.Ovf) (ins ins' : Array TGStream) (T : ℕ)
    (a b s s' : ℕ → TV)
    (ha0 : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none=some (a t))
    (ha1 : ∀ t ≤ T, (ins'[0]?.bind (·[t]?)).getD none=some (a t))
    (hb0 : ∀ t ≤ T, (ins[1]?.bind (·[t]?)).getD none=some (b t))
    (hb1 : ∀ t ≤ T, (ins'[1]?.bind (·[t]?)).getD none=some (b t))
    (hs0 : ∀ t ≤ T, (ins[2]?.bind (·[t]?)).getD none=some (s t))
    (hs1 : ∀ t ≤ T, (ins'[2]?.bind (·[t]?)).getD none=some (s' t))
    (hw : ∀ t ≤ T, (s t).ty.w=(s' t).ty.w)
    (hbits : ∀ t ≤ T, (s t).bits=(s' t).bits) :
    twiddleGeneralRunStreams (twiddleGeneralTableContext p plan q o) ins T=
      twiddleGeneralRunStreams (twiddleGeneralTableContext p plan q o) ins' T := by
  let c := twiddleGeneralTableContext p plan q o
  have hframe := tgtCreate_retag c ha ins ins' T a b s s' ha0 ha1 hb0 hb1 hs0 hs1 hw hbits
  have hc : coeffGenTableRunStreams ⟨twiddleGeneralCoeffParams p,plan,none⟩
      #[tgInput ins T 2,tgAt (tgCreate c ins T) T 0] T=
    coeffGenTableRunStreams ⟨twiddleGeneralCoeffParams p,plan,none⟩
      #[tgInput ins' T 2,tgAt (tgCreate c ins' T) T 0] T := by
    apply coeffGenTableRunStreams_sync_reset_congr _ ha
    · intro t ht
      simp [tgInput_sample _ _ _ _ ht,hs0 t ht,hs1 t ht,hbits t ht]
    · intro _
      rw [hframe]
      rfl
  apply tgtRun_afterCoeff_congr
  simpa [tgCoeff,tgCoeffPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,c,
    twiddleGeneralTableContext,ha,runBlockStreams] using congrArg
      (fun r : TGOutputs => (List.range 2).toArray.map fun j => r[j]?.getD (Array.replicate (T+1) none)) hc

/-- A finite copy of the same data prefix and the unsigned one-bit view of reset. -/
def tgtResetInputs (ins : Array TGStream) (T : ℕ) (rst : ℕ → Bool) : Array TGStream :=
  #[tgInput ins T 0,tgInput ins T 1,
    (List.range (T+1)).toArray.map fun t => some (twiddleStageTwoControl (rst t))]

@[simp] theorem tgtResetInputs_data (ins : Array TGStream) (T : ℕ) (rst : ℕ → Bool)
    (k t : ℕ) (hk : k<2) (ht : t ≤ T) :
    ((tgtResetInputs ins T rst)[k]?.bind (·[t]?)).getD none=(ins[k]?.bind (·[t]?)).getD none := by
  interval_cases k <;> simp [tgtResetInputs,tgInput_sample _ _ _ _ ht]

@[simp] theorem tgtResetInputs_reset (ins : Array TGStream) (T : ℕ) (rst : ℕ → Bool)
    (t : ℕ) (ht : t ≤ T) :
    ((tgtResetInputs ins T rst)[2]?.bind (·[t]?)).getD none=some (twiddleStageTwoControl (rst t)) := by
  simp [tgtResetInputs,show t<T+1 by omega]

/-- Boolean and unsigned control tags are distinct; actual source semantics,
not an equality between those tags, justifies this normalization. -/
theorem tgtTableRun_syncTV (p : TwiddleP) (ha : p.async=false) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Casper.Fixed.Ovf) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool)
    (ha0 : ∀ t ≤ T, (ins[0]?.bind (·[t]?)).getD none=some (a t))
    (hb0 : ∀ t ≤ T, (ins[1]?.bind (·[t]?)).getD none=some (b t))
    (hs0 : ∀ t ≤ T, (ins[2]?.bind (·[t]?)).getD none=some (syncTV (rst t))) :
    twiddleGeneralRunStreams (twiddleGeneralTableContext p plan q o) ins T=
      twiddleGeneralRunStreams (twiddleGeneralTableContext p plan q o) (tgtResetInputs ins T rst) T := by
  apply tgtTableRun_retag p ha plan q o ins (tgtResetInputs ins T rst) T a b
    (fun t => syncTV (rst t)) (fun t => twiddleStageTwoControl (rst t)) ha0
    (fun t ht => by rw [tgtResetInputs_data ins T rst 0 t (by omega) ht]; exact ha0 t ht) hb0 (fun t ht => by rw [tgtResetInputs_data ins T rst 1 t (by omega) ht]; exact hb0 t ht) hs0
    (fun t ht => tgtResetInputs_reset ins T rst t ht)
  · intro t _; rfl
  · intro t _; rfl

end Casper.Blocks
