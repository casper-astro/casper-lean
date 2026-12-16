/- The real first-scan address and enable delays of the in-place reorder. -/
import CasperLean.Blocks.ReorderRunInPlaceCounter
import CasperLean.Blocks.ReorderRunInPlacePositiveTraceCore
import CasperLean.Blocks.ReorderRunOrder2AddressValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def ripAddressPort (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T i : ℕ) : Array (Option TV) :=
  reorderInPlacePort T (((reorderInPlaceStart map ml bl fl b ins T)[i]!).getD #[]) 1

private theorem rip_daddr0_stream (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ripAddressPort map ml bl fl b ins T 27 =
      reorderO2First T (runBlockStreams ins T (.delay 1 true)
        [reorderInPlaceCounter map ml bl fl b ins T]) := by
  cases b <;> simp [ripAddressPort,reorderInPlaceCounter,reorderInPlaceStart,
    reorderInPlacePort,reorderInPlacePrims,reorderO2First]

private theorem rip_daddr1_stream (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ripAddressPort map ml bl fl b ins T (31+reorderInPlaceExtra b) =
      reorderO2First T (runBlockStreams ins T (.delay ml true)
        [ripAddressPort map ml bl fl b ins T 27]) := by
  cases b <;> simp [ripAddressPort,reorderInPlaceStart,reorderInPlacePort,
    reorderInPlacePrims,reorderInPlaceExtra,reorderO2First]

private theorem rip_den_stream (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ripAddressPort map ml bl fl b ins T (30+reorderInPlaceExtra b) =
      rsoDelay ins T (1+ml) (rsoInput ins T 1) := by
  cases b <;> simp [ripAddressPort,reorderInPlaceStart,reorderInPlacePort,
    reorderInPlacePrims,reorderInPlaceExtra,rsoDelay,rsoInput,reorderO1First]

private theorem rip_dsync_stream (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ripAddressPort map ml bl fl b ins T 21 =
      rsoDelay ins T 1 (rsoInput ins T 0) := by
  cases b <;> simp [ripAddressPort,reorderInPlaceStart,reorderInPlacePort,
    reorderInPlacePrims,rsoDelay,rsoInput,reorderO1First]

/-- The current-map B address is the actual pre-update counter delayed one cycle. -/
theorem reorderInPlaceSource_daddr0_hw {N : ℕ} [NeZero N]
    (c : Reorder.HW.Cfg N 1 ℕ) (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (ml bl fl : ℕ) (b : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (t : ℕ) (ht : t≤T) :
    reorderInPlaceSourceSample map ml bl fl b ins T 27 1 t =
      some ⟨{w:=Nat.log2 (map.length-1)+1},(c.daddr0 t).val⟩ := by
  change (ripAddressPort map ml bl fl b ins T 27)[t]?.getD none = _
  rw [rip_daddr0_stream]
  rw [rdoDelay_value ins T 1 _ _ (fun u => (c.cnt u).val)
    (fun u hu => reorderInPlaceCounter_hw c map hLen hpow hv ml bl fl b ins T hs he u hu) t ht]
  by_cases h : 1≤t <;> simp [delayed,Reorder.HW.Cfg.daddr0,Reorder.HW.dly,h]

/-- The current-map A address includes the real second delay of `map_latency`. -/
theorem reorderInPlaceSource_daddr1_hw {N : ℕ} [NeZero N]
    (c : Reorder.HW.Cfg N 1 ℕ) (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (b : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (t : ℕ) (ht : t≤T) :
    reorderInPlaceSourceSample map c.ml c.bl c.fl b ins T (31+reorderInPlaceExtra b) 1 t =
      some ⟨{w:=Nat.log2 (map.length-1)+1},(c.daddr1 t).val⟩ := by
  change (ripAddressPort map c.ml c.bl c.fl b ins T (31+reorderInPlaceExtra b))[t]?.getD none = _
  rw [rip_daddr1_stream]
  rw [rdoDelay_value ins T c.ml (ripAddressPort map c.ml c.bl c.fl b ins T 27)
    {w:=Nat.log2 (map.length-1)+1} (fun u => (c.daddr0 u).val)
    (fun u hu => by
      simpa only [ripAddressPort,reorderInPlaceSourceSample] using
        reorderInPlaceSource_daddr0_hw c map hLen hpow hv c.ml c.bl c.fl b ins T hs he u hu) t ht]
  by_cases h : c.ml≤t <;> simp [delayed,Reorder.HW.Cfg.daddr1,Reorder.HW.dly,h]

/-- The writable current-map enable is the real source enable delayed `1+ml`. -/
theorem reorderInPlaceSource_den_hw {N : ℕ} [NeZero N]
    (c : Reorder.HW.Cfg N 1 ℕ) (map : List ℤ)
    (b : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (t : ℕ) (ht : t≤T) :
    reorderInPlaceSourceSample map c.ml c.bl c.fl b ins T (30+reorderInPlaceExtra b) 1 t =
      some (syncTV (c.den t)) := by
  change (ripAddressPort map c.ml c.bl c.fl b ins T (30+reorderInPlaceExtra b))[t]?.getD none = _
  rw [rip_den_stream]
  exact rsoDelay_bool ins T (1+c.ml) _ c.en
    (fun u hu => (rsoInput_sample ins T 1 u hu).trans (he u hu)) t ht

/-- The map-source reset is sync delayed one cycle, with the real false startup. -/
theorem reorderInPlaceSource_dsync_hw {N : ℕ} [NeZero N]
    (c : Reorder.HW.Cfg N 1 ℕ) (map : List ℤ) (hv : c.v=.stock)
    (ml bl fl : ℕ) (b : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (t : ℕ) (ht : t≤T) :
    reorderInPlaceSourceSample map ml bl fl b ins T 21 1 t =
      some (syncTV (c.dsync t)) := by
  change (ripAddressPort map ml bl fl b ins T 21)[t]?.getD none = _
  rw [rip_dsync_stream, rsoDelay_bool ins T 1 _ c.sync
    (fun u hu => (rsoInput_sample ins T 0 u hu).trans (hs u hu)) t ht]
  have ha : c.asy = c.sync := by
    funext u
    simp [Reorder.HW.Cfg.asy,Reorder.addrSync,hv,Reorder.HW.Cfg.sync]
  simp only [Reorder.HW.Cfg.dsync,ha]

end Casper.Blocks
