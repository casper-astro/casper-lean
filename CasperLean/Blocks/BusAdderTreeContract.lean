import CasperLean.Blocks.BusAdderTreeSemantics
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.BusAdderTree

open Casper.HW Casper.Fixed Casper.Blocks Casper.Blocks.AdderTreeFamily

theorem valid_lane_width (r : Resolved) (hr : r.Valid) (j : Fin r.lanes.length) :
    0 < (r.lanes.get j).width :=
  (hr.lanesOK _ (List.get_mem _ _)).1.1

theorem valid_float_format (r : Resolved) (hr : r.Valid) (hf : r.floating = true)
    (j : Fin r.lanes.length) : (floatFormat r j).Valid := by
  obtain ⟨he, hp, hw, hs⟩ := hr.format hf
  have hwidth := hw (r.lanes.get j) (List.get_mem _ _)
  have hfrac : selectedFraction (childConfig r) = r.fraction := by
    cases hc : r.custom with
    | false =>
      have h := hs hc
      simp [selectedFraction, childConfig, hf, hc, h.2]
    | true => simp [selectedFraction, childConfig, hf, hc]
  simp only [floatFormat, effectiveFormat, FloatFormat.Valid, hfrac,
    componentTy, laneTy]
  rw [hwidth.1]
  constructor <;> omega

/-- Public arithmetic contract. Fixed lanes use a flat decoded sum; floating
lanes use the independently specified rounded frame tree at every count. -/
def publicSpec (r : Resolved) (x : Nat → Nat → Nat) (miscIn : Nat → TV)
    (t : Nat) : Output :=
  { data := if r.floating then
      some (floatSpecOutput r x t)
    else some (fixedSpecOutput r x t)
    misc := miscSpec r miscIn t }

theorem resolved_complete_contract (r : Resolved) (hr : r.Valid)
    (x : Nat → Nat → Nat) (miscIn : Nat → TV) (t : Nat) :
    run r (fullHistory x) (fun s => some (miscIn s)) t = publicSpec r x miscIn t := by
  cases hf : r.floating with
  | false =>
    simpa [publicSpec, hf] using fixed_complete_contract r hf (by have := hr.count; omega)
      (valid_lane_width r hr) x miscIn t
  | true =>
    simpa [publicSpec, hf] using floating_complete_contract r hf hr
      (valid_float_format r hr hf) x miscIn t

/-- The top-level theorem discharges the operational assumptions from the
actual initializer result; no output correctness hypothesis is accepted. -/
theorem family_contract (p : Config) (r : Resolved) (h : resolve p = .ready r)
    (x : Nat → Nat → Nat) (miscIn : Nat → TV) (t : Nat) :
    r.Valid ∧
    run r (fullHistory x) (fun s => some (miscIn s)) t = publicSpec r x miscIn t := by
  have hr := resolved_valid p r h
  exact ⟨hr, resolved_complete_contract r hr x miscIn t⟩

theorem initialized_family_partition (p : Config) :
    ConfigurationPartition p ∧
    ∀ r, resolve p = .ready r → ∀ x miscIn t,
      run r (fullHistory x) (fun s => some (miscIn s)) t = publicSpec r x miscIn t := by
  exact ⟨full_configuration_partition p,
    fun r hr x miscIn t => (family_contract p r hr x miscIn t).2⟩

theorem fixed_event_value (r : Resolved) (hr : r.Valid)
    (_hf : r.floating = false) (j : Fin r.lanes.length)
    (x : Nat → Nat → Nat) (s : Nat) :
    fixedExec r j (fullHistory x) (s + totalLatency r) =
      some (fixedSpecComponent r j x (s + totalLatency r)) ∧
    (fixedSpecComponent r j x (s + totalLatency r)).val =
      ∑ i : Fin r.nBusses, (expanded r j (x i.val s)).val ∧
    eventIds r j.val (s + totalLatency r) =
      (List.range r.nBusses).map (fun i => (s, i, j.val)) := by
  have hn : 0 < r.nBusses := by have := hr.count; omega
  refine ⟨fixed_component_contract r j hn (valid_lane_width r hr j) x _, ?_,
    delivery_events r s j.val⟩
  simpa using (fixed_component_numerical r j hn (valid_lane_width r hr j) x
    (s + totalLatency r)).2

theorem useful_output_every_frame (r : Resolved) (hr : r.Valid)
    (x : Nat → Nat → Nat) (s : Nat) :
    (dataExec r (fullHistory x) (s + totalLatency r)).isSome := by
  cases hf : r.floating with
  | false =>
    rw [fixed_data_contract r hf (by have := hr.count; omega) (valid_lane_width r hr) x]
    rfl
  | true =>
    rw [floating_data_contract r hf hr (valid_float_format r hr hf) x]
    rfl

theorem floating_odd_delivery (r : Resolved) (hr : r.Valid) (hf : r.floating = true)
    (ho : r.nBusses % 2 = 1) (j : Fin r.lanes.length) (x : Nat → Nat → Nat) (s : Nat) :
    3 ≤ r.nBusses ∧
    floatExec r j (fullHistory x) (s + totalLatency r) =
      some (floatSpecComponent r j x (s + totalLatency r)) ∧
    dataExec r (fullHistory x) (s + totalLatency r) =
      some (floatSpecOutput r x (s + totalLatency r)) ∧
    (∃ tree, sourceForConfig (childConfig r) = some (.unsignedCast tree) ∧
      (r.nBusses - 1, true) ∈ tree.leafCastWrapped) := by
  have hn := hr.count
  obtain ⟨tree, ht, hl, _⟩ := all_floating_leaves_cast r hr hf
  exact ⟨by omega, floating_component_contract r j hf hr (valid_float_format r hr hf j) x _,
    floating_delivery r hf hr (valid_float_format r hr hf) x s,
    ⟨tree, ht, by rw [hl]; exact List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega : r.nBusses - 1 < r.nBusses), rfl⟩⟩⟩

theorem balanced_delivery (r : Resolved) (hr : r.Valid) (hf : r.floating = true)
    (k : Nat) (hk : r.nBusses = 2 ^ k) (x : Nat → Nat → Nat) (s : Nat) :
    (∃ tree, sourceForConfig (childConfig r) = some (.unsignedCast tree) ∧ tree.hasDelay = false) ∧
    dataExec r (fullHistory x) (s + k * r.latency) =
      some (floatSpecOutput r x (s + k * r.latency)) := by
  obtain ⟨tree, ht, _, hd⟩ := all_floating_leaves_cast r hr hf
  have h : totalLatency r = k * r.latency := by
    rw [totalLatency, ← sourceStages_eq_ceilLog2, hk, sourceStages_pow2]
  exact ⟨⟨tree, ht, hd.mpr ⟨k, hk⟩⟩, by
    rw [← h]
    exact floating_delivery r hf hr (valid_float_format r hr hf) x s⟩

theorem slice_exact (r : Resolved) (j : Fin r.lanes.length) (word : Nat) :
    let l := r.lanes.get j
    inputWidth r = (r.lanes.map (fun a => a.width.toNat)).sum ∧
    expanded r j word =
      ⟨{w := l.width.toNat, bp := l.bp, arith := if l.dtype = 1 then .signed else .unsigned,
         bool := l.dtype == 2},
       word / 2 ^ ((r.lanes.drop (j.val+1)).map (fun a => a.width.toNat)).sum % 2 ^ l.width.toNat⟩ :=
  ⟨rfl,rfl⟩

theorem component_inputs_exact (r : Resolved) (j : Fin r.lanes.length) (ins : PackedHistory)
    (i t : Nat) :
    componentInput r j ins i t = (ins i t).map (expanded r j) ∧
    floatInput r j ins i t = (ins i t).map (fun w =>
      ⟨.fixed (r.lanes.get j).width.toNat ((r.lanes.get j).dtype == 1) (r.lanes.get j).bp,
        (expanded r j w).bits⟩) := ⟨rfl,rfl⟩

theorem frame_output (r : Resolved) (hr : r.Valid)
    (x : Nat → Nat → Nat) (m : Nat → TV) (s : Nat) :
    let t := s + ceilLog2 r.nBusses * r.latency
    run r (fullHistory x) (fun u => some (m u)) t =
      ⟨some (if r.floating then floatSpecOutput r x t else fixedSpecOutput r x t),
        if r.misc then some (m s) else none⟩ := by
  dsimp only
  rw [resolved_complete_contract r hr]
  cases hf : r.floating <;> simp [publicSpec,miscSpec,hf,totalLatency]

/-- Compose the callback's validated redraw and the numerical contract. -/
theorem redraw_delivery (h : Key → Nat) (a : Args) (old : Drawing) (r : Resolved)
    (hr : resolve (readConfig a) = .ready r) (miss : sameState h old.cache a = false)
    (x : Nat → Nat → Nat) (m : Nat → TV) (s : Nat) :
    (invoke h false true [] a old).2.graph = some r ∧
    (run r (fullHistory x) (fun u => some (m u)) (s + totalLatency r)).data =
      some (if r.floating then floatSpecOutput r x (s + totalLatency r)
            else fixedSpecOutput r x (s + totalLatency r)) := by
  rw [(cache_round_trip h a old r hr miss).1]
  exact ⟨rfl, congrArg Output.data (frame_output r (resolved_valid _ _ hr) x m s)⟩

end Casper.BusAdderTree

namespace Casper.BusAdderTree
namespace Simulink
open Casper.Simulink Casper.HW

variable (r : Resolved) (miscTy : Ty)

def inputs : Ports :=
  join (bus (Fin r.nBusses) (packed (inputWidth r))) (bus (Fin r.misc.toNat) miscTy)

def outputs : Ports :=
  let types := List.ofFn fun j : Fin r.lanes.length =>
    if r.floating then componentTy r j
    else Blocks.AdderTreeFamily.treeFixedTy (fun _ : Fin r.nBusses => componentTy r j)
  join (single (packed (typesWidth types))) (bus (Fin r.misc.toNat) miscTy)

def words (x : Stream (inputs r miscTy)) (i t : Nat) : Nat :=
  if h : i < r.nBusses then ((x t).data (.inl ⟨i, h⟩)).toNat else 0

def sidePin (x : Stream (inputs r miscTy)) (t : Nat) : TV :=
  if h : 0 < r.misc.toNat then (x t).tv (.inr ⟨0, h⟩) else ⟨miscTy, 0⟩

def decode (x : Stream (inputs r miscTy)) (t : Nat) (y : Output) :
    PortFrame (outputs r miscTy) :=
  ⟨fun i => Bridge.unpack ((outputs r miscTy).ty i)
    (Sum.elim (fun _ => y.data) (fun _ => y.misc) i), shift (totalLatency r) false (pulses x) t⟩

def block : SimulinkBlock (inputs r miscTy) (outputs r miscTy) :=
  ⟨fun x t => decode r miscTy x t
    (run r (fullHistory (words r miscTy x)) (fun s => some (sidePin r miscTy x s)) t)⟩

theorem spec (p : Config) (h : resolve p = .ready r) :
    Spec (block r miscTy) (fun x t =>
      decode r miscTy x t (publicSpec r (words r miscTy x) (sidePin r miscTy x) t)) := by
  intro x
  funext t
  exact congrArg (decode r miscTy x t) (family_contract p r h _ _ t).2

theorem sync : SyncContract (block r miscTy) (totalLatency r) := ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.BusAdderTree
