import CasperLean.Blocks.BusReplicateResolved.Contract

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

/-- Payload-free event tracing through actual input/delay primitives and driver
lookups. The recursion budget is graph depth, not clock latency. Startup has no
contributing input event. Only port-one data edges are admitted here. -/
def eventOrigin (nl : Netlist BR) : ℕ → BR → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel+1, node, t =>
      match nl.prim node with
      | some (.inport 1) => some t
      | some (.delay L _) =>
          if L ≤ t then do
            let (parent,port) ← nl.driver node 1
            if port = 1 then eventOrigin nl fuel parent (t-L) else none
          else none
      | _ => none

/-- Identify the source event of the actual wire into a bus_create input lane. -/
def laneEventOrigin (nl : Netlist BR) (L lane t : ℕ) : Option ℕ := do
  let (node,port) ← nl.driver .bussify (lane+1)
  if port = 1 then eventOrigin nl (L+1) node t else none

theorem tree_prim_of_mem (p : P) (b : BR) (q : Prim)
    (hm : (b,q) ∈ (busReplicateTreeDrawing p).blocks) :
    (busReplicateTreeDrawing p).prim b = some q := by
  apply Netlist.prim_of_unique _ _ _ hm
  rintro ⟨b',q'⟩ hm' hb
  dsimp at hb
  subst b'
  have h1 := (brt_mem_blocks p _).mp hm
  have h2 := (brt_mem_blocks p _).mp hm'
  cases b <;> simp_all

theorem tree_prim_input (p : P) :
    (busReplicateTreeDrawing p).prim .inp = some (.inport 1) :=
  tree_prim_of_mem p _ _ ((brt_mem_blocks p _).mpr (Or.inl rfl))

theorem tree_prim_stage (p : P) (s i : ℕ)
    (hs : s < p.latency) (hi : i < busReplicateTreeCount p (s+1)) :
    (busReplicateTreeDrawing p).prim (.din s i) = some
      (.delay 1 (if busReplicateTreeCount p (s+1) = p.replication ∧ s ≠ p.latency-1
        then true else p.behavioral)) :=
  tree_prim_of_mem p _ _ ((brt_mem_blocks p _).mpr
    (Or.inr (Or.inr (Or.inl ⟨s,hs,i,hi,rfl⟩))))

/-- Every actual modulo-routed stage has exactly its stage depth in clocks,
independently of payloads, fanout sizes, and retiming flags. -/
theorem stage_event_origin (p : P) (hv : p.TreeValid) (s i : ℕ)
    (hs : s < p.latency) (hi : i < busReplicateTreeCount p (s+1)) (t : ℕ) :
    eventOrigin (busReplicateTreeDrawing p) (s+2) (.din s i) t = sourceEvent (s+1) t := by
  induction s generalizing i t with
  | zero =>
      rw [eventOrigin,tree_prim_stage p 0 i hs hi]
      dsimp only
      by_cases ht : 1 ≤ t
      · rw [ite_eq_left ht,brt_driver_din p 0 i hs hi]
        simp [eventOrigin,tree_prim_input,sourceEvent,ht]
      · simp [ht,sourceEvent]
  | succ s ih =>
      have hs' : s < p.latency := by omega
      have hcount := hv.2.2 s hs'
      have hp : i % busReplicateTreeCount p (s+1) < busReplicateTreeCount p (s+1) :=
        Nat.mod_lt _ hcount
      rw [eventOrigin,tree_prim_stage p (s+1) i hs hi]
      dsimp only
      by_cases ht : 1 ≤ t
      · rw [ite_eq_left ht,brt_driver_din p (s+1) i hs hi]
        change eventOrigin (busReplicateTreeDrawing p) (s+2)
          (.din s (i % busReplicateTreeCount p (s+1))) (t-1) = sourceEvent (s+2) t
        rw [ih _ hs' hp (t-1)]
        unfold sourceEvent
        by_cases hfill : s+2 ≤ t
        · simp [hfill,show s+1 ≤ t-1 by omega,show t-1-(s+1) = t-(s+2) by omega]
        · simp [hfill,show ¬s+1 ≤ t-1 by omega]
      · simp [ht,sourceEvent,show ¬s+1+1 ≤ t by omega]

theorem tree_lane_event_origin (p : P) (hv : p.TreeValid)
    (lane t : ℕ) (hlane : lane < p.replication) :
    laneEventOrigin (busReplicateTreeDrawing p) p.latency lane t = sourceEvent p.latency t := by
  rw [laneEventOrigin,brt_driver_pack p lane hlane]
  dsimp only
  have hlast : p.latency-1+1 = p.latency := by have := hv.2.1; omega
  have hcount := busReplicateTree_final_count p hv.2.1
  have h := stage_event_origin p hv (p.latency-1) lane (by have := hv.2.1; omega)
    (by simpa [hlast,hcount] using hlane) t
  simpa [hlast,show p.latency-1+2 = p.latency+1 by omega] using h

/-- Actual generated graph event identity for every active public configuration.
This theorem reads primitive/driver structure, so equal payloads cannot hide a
different source event. Together with active_delivery and lane/slot theorems,
it establishes exactly the intended R copies, with no extra event or reordering. -/
theorem active_event_identity (c : Config) (p : P) (hc : classify c = .active p)
    (nl : Netlist BR) (hg : «initialize» c = .ok nl) (lane t : ℕ)
    (hlane : lane < p.replication) :
    laneEventOrigin nl p.latency lane t = sourceEvent p.latency t := by
  obtain ⟨drawing,hd,hshape⟩ := active_structure c p hc
  have he : drawing = nl := by rw [hd] at hg; exact Except.ok.inj hg
  subst drawing
  have hp := active_parameters c p hc
  by_cases hl : p.latency = 0
  · simp only [hl,ite_true] at hshape
    rw [hshape,hl,laneEventOrigin,
      Casper.Blocks.br_driver_pack (toLegacy p) lane hlane]
    simp [toLegacy,hl,eventOrigin,Casper.Blocks.br_prim_inp,sourceEvent]
  · simp only [hl,ite_false] at hshape
    rw [hshape]
    exact tree_lane_event_origin p (usable_tree p hp.2.1 hp.2.2 (by omega)) lane t hlane

/-- Payload-free source identity of the actual optional misc output wiring.
The source draws either one direct input edge or one L-clock delay edge. -/
def miscEventOrigin (nl : Netlist BR) (t : ℕ) : Option ℕ := do
  let (node,port) ← nl.driver .misco 1
  if port ≠ 1 then none else
    match nl.prim node with
    | some (.inport 2) => some t
    | some (.delay L _) =>
        if L ≤ t then do
          let (parent,parentPort) ← nl.driver node 1
          if parentPort ≠ 1 then none else
            match nl.prim parent with
            | some (.inport 2) => some (t-L)
            | _ => none
        else none
    | _ => none

theorem tree_prim_misci (p : P) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).prim .misci = some (.inport 2) :=
  tree_prim_of_mem p _ _ ((brt_mem_blocks p _).mpr (Or.inr (Or.inl ⟨hm,rfl⟩)))

theorem tree_prim_dmisc (p : P) (hm : p.misc = true) :
    (busReplicateTreeDrawing p).prim .dmisc = some (.delay p.latency true) :=
  tree_prim_of_mem p _ _ ((brt_mem_blocks p _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm,rfl⟩)))))

theorem tree_misc_event_origin (p : P) (hm : p.misc = true) (t : ℕ) :
    miscEventOrigin (busReplicateTreeDrawing p) t = sourceEvent p.latency t := by
  simp [miscEventOrigin,brt_driver_misco p hm,tree_prim_dmisc p hm,
    brt_driver_dmisc p hm,tree_prim_misci p hm,sourceEvent]

/-- Exact event identity for the optional sideband, independently of its payload
and of the data lane payloads. Startup zero is not assigned an input event. -/
theorem active_misc_event_identity (c : Config) (p : P) (hc : classify c = .active p)
    (nl : Netlist BR) (hg : «initialize» c = .ok nl) (hm : p.misc = true) (t : ℕ) :
    miscEventOrigin nl t = sourceEvent p.latency t := by
  obtain ⟨drawing,hd,hshape⟩ := active_structure c p hc
  have he : drawing = nl := by rw [hd] at hg; exact Except.ok.inj hg
  subst drawing
  by_cases hl : p.latency = 0
  · simp only [hl,ite_true] at hshape
    rw [hshape,miscEventOrigin,Casper.Blocks.br_driver_misco (toLegacy p) hm]
    simp [show (toLegacy p).latency = 0 from hl,
      Casper.Blocks.br_prim_misci (toLegacy p) hm,sourceEvent,hl]
  · simp only [hl,ite_false] at hshape
    rw [hshape]
    exact tree_misc_event_origin p hm t

end Casper.Blocks.BusReplicateResolved
