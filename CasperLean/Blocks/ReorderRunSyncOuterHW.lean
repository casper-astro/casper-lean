/- Physical reorder sync outputs through the actual nested enabled sync-delay runner. -/
import CasperLean.Blocks.ReorderRunSyncOuterValues
import CasperLean.Blocks.ReorderRunControlValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

private def rsoPre (ins : Array (Array (Option TV))) (T P : ℕ) (k : ℕ) :=
  rsoDelay ins T P (rsoInput ins T k)
private def rsoGate (ins : Array (Array (Option TV))) (T P : ℕ) :=
  rsoOr ins T (rsoPre ins T P 0) (rsoPre ins T P 1)
private def rsoPulse (ins : Array (Array (Option TV))) (T P N : ℕ) :=
  rsoChild T N (rsoPre ins T P 0) (rsoGate ins T P)
private def rsoResult (ins : Array (Array (Option TV))) (T P Q N : ℕ) :=
  rsoDelay ins T Q (rsoPulse ins T P N)

theorem rsoResult_bool (ins : Array (Array (Option TV))) (T P Q N : ℕ)
    (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    (rsoResult ins T P Q N)[t]?.getD none =
      some (syncTV (Reorder.HW.dly Q false
        (fun u => syncOutputEn N (Reorder.HW.dly P false s)
          (fun v => Reorder.HW.dly P false s v || Reorder.HW.dly P false e v) u) t)) := by
  let sp := Reorder.HW.dly P false s
  let ep := Reorder.HW.dly P false e
  have hsi (u : ℕ) (hu : u≤T) : (rsoInput ins T 0)[u]?.getD none =
      some (syncTV (s u)) := by rw [rsoInput_sample ins T 0 u hu]; exact hs u hu
  have hei (u : ℕ) (hu : u≤T) : (rsoInput ins T 1)[u]?.getD none =
      some (syncTV (e u)) := by rw [rsoInput_sample ins T 1 u hu]; exact he u hu
  have hsp (u : ℕ) (hu : u≤T) : (rsoPre ins T P 0)[u]?.getD none =
      some (syncTV (sp u)) := by
    exact rsoDelay_bool ins T P _ s hsi u hu
  have hep (u : ℕ) (hu : u≤T) : (rsoPre ins T P 1)[u]?.getD none =
      some (syncTV (ep u)) := by
    exact rsoDelay_bool ins T P _ e hei u hu
  have hg (u : ℕ) (hu : u≤T) : (rsoGate ins T P)[u]?.getD none =
      some (syncTV (sp u || ep u)) := by
    exact rsoOr_bool ins T _ _ sp ep hsp hep u hu
  have hp (u : ℕ) (hu : u≤T) : (rsoPulse ins T P N)[u]?.getD none =
      some (syncTV (syncOutputEn N sp (fun v => sp v || ep v) u)) := by
    exact rsoChild_bool T N _ _ sp (fun v => sp v || ep v) hsp hg u hu
  exact rsoDelay_bool ins T Q _ _ hp t ht

/-- Actual order-one physical sync output, before invoking the HW marker equality. -/
theorem reorderO1_sync_bool (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    ((reorderO1Outputs map ml bl fl ins T)[0]!)[t]?.getD none =
      some (syncTV (Reorder.HW.dly (bl+fl) false
        (fun u => syncOutputEn map.length (Reorder.HW.dly (ml+2) false s)
          (fun v => Reorder.HW.dly (ml+2) false s v ||
            Reorder.HW.dly (ml+2) false e v) u) t)) := by
  rw [reorderO1_sync_chain]
  exact rsoResult_bool ins T (ml+2) (bl+fl) map.length s e hs he t ht

/-- Actual order-two physical sync output has one fewer pre-delay cycle. -/
theorem reorderO2_sync_bool (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    ((reorderO2Outputs map ml bl fl bramMap ins T)[0]!)[t]?.getD none =
      some (syncTV (Reorder.HW.dly (bl+fl) false
        (fun u => syncOutputEn map.length (Reorder.HW.dly (ml+1) false s)
          (fun v => Reorder.HW.dly (ml+1) false s v ||
            Reorder.HW.dly (ml+1) false e v) u) t)) := by
  rw [reorderO2_sync_chain]
  exact rsoResult_bool ins T (ml+1) (bl+fl) map.length s e hs he t ht

end Casper.Blocks
