/- Generated and physical interfaces of the original in-place feedback runner. -/
import CasperLean.Blocks.ReorderRunInPlaceReplay
import CasperLean.Blocks.ReorderRunInPlaceControl
import CasperLean.Blocks.ReorderRunInPlaceInterface

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

/-- The successful source initializer executes the exact recursive residual
trace, including unresolved cells and computed missing samples. -/
theorem reorderSyncInPlace_sem (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T =
      reorderInPlaceOutputs map ml bl fl bramMap ins T := by
  rw [reorderSyncInPlace_generate map ml bl fl bramMap order hN hpow horder ho]
  exact reorderSyncInPlaceRaw_run map ml bl fl bramMap ins T

/-- Every physical output of the returned source graph comes from that same
actual recursive trace and the interface's three finite input prefixes. -/
theorem reorderSyncInPlace_out (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order)
    (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ)
    (nl : Netlist ReorderV)
    (hg : reorder (reorderSyncParams map ml bl fl bramMap) = .ok nl) :
    nl.out inp fuel n t =
      ((reorderInPlaceOutputs map ml bl fl bramMap (reorderInPlaceOutInputs inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
  rw [reorderSyncInPlace_out_eq_sem map ml bl fl bramMap order hN hpow horder ho inp fuel n t nl hg,
    reorderSyncInPlace_sem map ml bl fl bramMap order hN hpow horder ho]

/-- The physical valid stream survives feedback replay unchanged. Its exact
delay needs only a present enable prefix, with no data or sync premise. -/
theorem reorderInPlaceOutputs_valid_value (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((reorderInPlaceOutputs map ml bl fl bramMap ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (ml+2+bl+fl) 0 x t⟩ := by
  simpa [reorderInPlaceOutputs,reorderInPlace_start_valid_o1,reorderRunAt,reorderInPlacePort] using
    reorderInPlace_start_valid_value map ml bl fl bramMap ins T ty x hx t ht

/-- The original sync path retains the actual enabled countdown, including
reloads and stalls, while the data feedback trace is computed separately. -/
theorem reorderInPlaceOutputs_sync_bool (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    ((reorderInPlaceOutputs map ml bl fl bramMap ins T)[0]?.bind (·[t]?)).getD none =
      some (syncTV (Reorder.HW.dly (bl+fl) false
        (fun u => syncOutputEn map.length (Reorder.HW.dly (ml+2) false s)
          (fun v => Reorder.HW.dly (ml+2) false s v ||
            Reorder.HW.dly (ml+2) false e v) u) t)) := by
  simpa [reorderInPlaceOutputs,reorderInPlace_start_sync_o1,reorderRunAt,reorderInPlacePort] using
    reorderInPlace_start_sync_bool map ml bl fl bramMap ins T s e hs he t ht

theorem reorderSyncInPlace_sem_valid_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) (ht : t≤T) :
    ((Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T)[1]?.bind
      (·[t]?)).getD none = some ⟨ty,delayed (ml+2+bl+fl) 0 x t⟩ := by
  rw [reorderSyncInPlace_sem map ml bl fl bramMap order hN hpow horder ho]
  exact reorderInPlaceOutputs_valid_value map ml bl fl bramMap ins T ty x hx t ht

theorem reorderSyncInPlace_sem_sync_bool (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u))) (ht : t≤T) :
    ((Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T)[0]?.bind
      (·[t]?)).getD none =
      some (syncTV (Reorder.HW.dly (bl+fl) false
        (fun u => syncOutputEn map.length (Reorder.HW.dly (ml+2) false s)
          (fun v => Reorder.HW.dly (ml+2) false s v ||
            Reorder.HW.dly (ml+2) false e v) u) t)) := by
  rw [reorderSyncInPlace_sem map ml bl fl bramMap order hN hpow horder ho]
  exact reorderInPlaceOutputs_sync_bool map ml bl fl bramMap ins T s e hs he t ht

/-- The returned netlist's physical valid port has the source delay. -/
theorem reorderSyncInPlace_out_valid_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u≤t, inp 2 u = some ⟨ty,x u⟩)
    (nl : Netlist ReorderV)
    (hg : reorder (reorderSyncParams map ml bl fl bramMap) = .ok nl) :
    nl.out inp fuel 2 t = some ⟨ty,delayed (ml+2+bl+fl) 0 x t⟩ := by
  rw [reorderSyncInPlace_out map ml bl fl bramMap order hN hpow horder ho inp fuel 2 t nl hg]
  apply reorderInPlaceOutputs_valid_value map ml bl fl bramMap _ t ty x _ t (Nat.le_refl t)
  intro u hu
  rw [reorderInPlaceOutInputs_sample inp t 1 u (by omega) hu]
  exact hx u hu

/-- The returned netlist's physical sync port implements the actual finite
Boolean-prefix countdown chain, with no data-input premise. -/
theorem reorderSyncInPlace_out_sync_bool (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (s e : ℕ → Bool)
    (hs : ∀ u≤t, inp 1 u = some (syncTV (s u)))
    (he : ∀ u≤t, inp 2 u = some (syncTV (e u)))
    (nl : Netlist ReorderV)
    (hg : reorder (reorderSyncParams map ml bl fl bramMap) = .ok nl) :
    nl.out inp fuel 1 t =
      some (syncTV (Reorder.HW.dly (bl+fl) false
        (fun u => syncOutputEn map.length (Reorder.HW.dly (ml+2) false s)
          (fun v => Reorder.HW.dly (ml+2) false s v ||
            Reorder.HW.dly (ml+2) false e v) u) t)) := by
  rw [reorderSyncInPlace_out map ml bl fl bramMap order hN hpow horder ho inp fuel 1 t nl hg]
  apply reorderInPlaceOutputs_sync_bool map ml bl fl bramMap _ t s e _ _ t (Nat.le_refl t)
  · intro u hu
    rw [reorderInPlaceOutInputs_sample inp t 0 u (by omega) hu]
    exact hs u hu
  · intro u hu
    rw [reorderInPlaceOutInputs_sample inp t 1 u (by omega) hu]
    exact he u hu

end Casper.Blocks
