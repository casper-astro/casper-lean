/- Structural cleanup for the mixed bus_expand graph. -/
import CasperLean.Blocks.BusExpandMixedProofs
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

theorem bmx_blocks_mem (lanes : List BusExpandMixedLane) (v : BE × Prim) :
    v ∈ (busExpandMixedDrawing lanes).blocks ↔ v = (.busIn,.inport 1) ∨
      ∃ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = true ∧
        (v = (.slice (lanes.length-q),.sliceU (busExpandMixedLane lanes q).width
          (-(busExpandMixedOffset lanes q : ℤ)) ((busExpandMixedLane lanes q).kind = .boolean)) ∨
         ((busExpandMixedLane lanes q).kind ≠ .boolean ∧
          v = (.reint (lanes.length-q),.reinterpret
            (if (busExpandMixedLane lanes q).kind = .signed then .signed else .unsigned)
            (busExpandMixedLane lanes q).bp)) ∨
         v = (.out (lanes.length-q),.outport (busExpandMixedPort lanes q))) := by
  simp only [busExpandMixedDrawing,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap,List.mem_range]
  apply or_congr_right
  apply exists_congr
  intro q
  cases hk : (busExpandMixedLane lanes q).kind <;>
    simp [busExpandMixedBlocks,BusExpandMixedKind.kept,hk]

theorem bmx_wires_mem (lanes : List BusExpandMixedLane) (v : Wire BE) :
    v ∈ (busExpandMixedDrawing lanes).wires ↔
      ∃ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = true ∧
        (v = ⟨.busIn,1,.slice (lanes.length-q),1⟩ ∨
         ((busExpandMixedLane lanes q).kind ≠ .boolean ∧
          v = ⟨.slice (lanes.length-q),1,.reint (lanes.length-q),1⟩) ∨
         v = ⟨if (busExpandMixedLane lanes q).kind = .boolean then .slice (lanes.length-q)
           else .reint (lanes.length-q),1,.out (lanes.length-q),1⟩) := by
  simp only [busExpandMixedDrawing,List.mem_flatMap,List.mem_range]
  apply exists_congr
  intro q
  cases hk : (busExpandMixedLane lanes q).kind <;>
    simp [busExpandMixedWires,BusExpandMixedKind.kept,hk]

theorem bmx_prim_in (lanes : List BusExpandMixedLane) :
    (busExpandMixedDrawing lanes).prim .busIn = some (.inport 1) := by
  apply Netlist.prim_of_unique
  · exact (bmx_blocks_mem lanes _).mpr (Or.inl rfl)
  · intro v hv heq
    rcases (bmx_blocks_mem lanes v).mp hv with h | ⟨i,hi,hk,h|⟨hb,h⟩|h⟩
    · cases h; rfl
    · cases h; cases heq
    · cases h; cases heq
    · cases h; cases heq

theorem bmx_prim_slice (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length)
    (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).prim (.slice (lanes.length-q)) = some
      (.sliceU (busExpandMixedLane lanes q).width (-(busExpandMixedOffset lanes q : ℤ))
        ((busExpandMixedLane lanes q).kind = .boolean)) := by
  apply Netlist.prim_of_unique
  · exact (bmx_blocks_mem lanes _).mpr (Or.inr ⟨q,hq,hk,Or.inl rfl⟩)
  · intro v hv heq
    rcases (bmx_blocks_mem lanes v).mp hv with h | ⟨i,hi,hk',h|⟨hb,h⟩|h⟩
    · cases h; cases heq
    · cases h
      simp at heq
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases heq
    · cases h; cases heq

theorem bmx_prim_reint (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length)
    (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean) :
    (busExpandMixedDrawing lanes).prim (.reint (lanes.length-q)) = some
      (.reinterpret (if (busExpandMixedLane lanes q).kind = .signed then .signed else .unsigned)
        (busExpandMixedLane lanes q).bp) := by
  apply Netlist.prim_of_unique
  · exact (bmx_blocks_mem lanes _).mpr (Or.inr ⟨q,hq,hk,Or.inr (Or.inl ⟨hb,rfl⟩)⟩)
  · intro v hv heq
    rcases (bmx_blocks_mem lanes v).mp hv with h | ⟨i,hi,hk',h|⟨hb',h⟩|h⟩
    · cases h; cases heq
    · cases h; cases heq
    · cases h
      simp at heq
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases heq

theorem bmx_prim_out (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length)
    (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).prim (.out (lanes.length-q)) = some
      (.outport (busExpandMixedPort lanes q)) := by
  apply Netlist.prim_of_unique
  · exact (bmx_blocks_mem lanes _).mpr (Or.inr ⟨q,hq,hk,Or.inr (Or.inr rfl)⟩)
  · intro v hv heq
    rcases (bmx_blocks_mem lanes v).mp hv with h | ⟨i,hi,hk',h|⟨hb,h⟩|h⟩
    · cases h; cases heq
    · cases h; cases heq
    · cases h; cases heq
    · cases h
      simp at heq
      have : i = q := by omega
      subst i
      rfl

theorem bmx_driver_slice (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length)
    (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).driver (.slice (lanes.length-q)) 1 = some (.busIn,1) := by
  apply Netlist.driver_of_unique
  · exact (bmx_wires_mem lanes _).mpr ⟨q,hq,hk,Or.inl rfl⟩
  · intro w hw hd hp
    rcases (bmx_wires_mem lanes w).mp hw with ⟨i,hi,hk',h|⟨hb,h⟩|h⟩
    · cases h; rfl
    · cases h; cases hd
    · cases h; cases hd

theorem bmx_driver_reint (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length)
    (hk : (busExpandMixedLane lanes q).kind.kept = true)
    (hb : (busExpandMixedLane lanes q).kind ≠ .boolean) :
    (busExpandMixedDrawing lanes).driver (.reint (lanes.length-q)) 1 = some (.slice (lanes.length-q),1) := by
  apply Netlist.driver_of_unique
  · exact (bmx_wires_mem lanes _).mpr ⟨q,hq,hk,Or.inr (Or.inl ⟨hb,rfl⟩)⟩
  · intro w hw hd hp
    rcases (bmx_wires_mem lanes w).mp hw with ⟨i,hi,hk',h|⟨hb',h⟩|h⟩
    · cases h; cases hd
    · cases h
      simp at hd
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases hd

theorem bmx_driver_out (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length)
    (hk : (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).driver (.out (lanes.length-q)) 1 =
      some (if (busExpandMixedLane lanes q).kind = .boolean then .slice (lanes.length-q)
        else .reint (lanes.length-q),1) := by
  apply Netlist.driver_of_unique
  · exact (bmx_wires_mem lanes _).mpr ⟨q,hq,hk,Or.inr (Or.inr rfl)⟩
  · intro w hw hd hp
    rcases (bmx_wires_mem lanes w).mp hw with ⟨i,hi,hk',h|⟨hb',h⟩|h⟩
    · cases h; cases hd
    · cases h; cases hd
    · cases h
      simp at hd
      have : i = q := by omega
      subst i
      rfl

/-- Any nonempty set of retained divisions gives an entirely connected drawing. -/
theorem busExpandMixed_drawing_clean (lanes : List BusExpandMixedLane)
    (hn : ∃ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = true) :
    (busExpandMixedDrawing lanes).clean = busExpandMixedDrawing lanes := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    rcases (bmx_blocks_mem lanes (b,p)).mp hb with h | ⟨q,hq,hk,h|⟨hbool,h⟩|h⟩
    · cases h; simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [bmx_driver_slice lanes q hq hk]
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [bmx_driver_reint lanes q hq hk hbool]
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [bmx_driver_out lanes q hq hk]
  · intro b p hb
    rcases (bmx_blocks_mem lanes (b,p)).mp hb with h | ⟨q,hq,hk,h|⟨hbool,h⟩|h⟩
    · cases h
      obtain ⟨q,hq,hk⟩ := hn
      refine ⟨⟨.busIn,1,.slice (lanes.length-q),1⟩,?_,?_⟩
      · exact (bmx_wires_mem lanes _).mpr ⟨q,hq,hk,Or.inl rfl⟩
      · simp
    · cases h
      refine ⟨⟨.busIn,1,.slice (lanes.length-q),1⟩,?_,?_⟩
      · exact (bmx_wires_mem lanes _).mpr ⟨q,hq,hk,Or.inl rfl⟩
      · simp
    · cases h
      refine ⟨⟨.slice (lanes.length-q),1,.reint (lanes.length-q),1⟩,?_,?_⟩
      · exact (bmx_wires_mem lanes _).mpr ⟨q,hq,hk,Or.inr (Or.inl ⟨hbool,rfl⟩)⟩
      · simp
    · cases h
      refine ⟨⟨if (busExpandMixedLane lanes q).kind = .boolean then .slice (lanes.length-q)
          else .reint (lanes.length-q),1,.out (lanes.length-q),1⟩,?_,?_⟩
      · exact (bmx_wires_mem lanes _).mpr ⟨q,hq,hk,Or.inr (Or.inr rfl)⟩
      · simp

/-- Successful generator output and exact cleaned drawing for mixed lanes. -/
theorem busExpandMixed_generate (lanes : List BusExpandMixedLane)
    (hv : ∀ l ∈ lanes, l.Valid)
    (hn : ∃ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = true) :
    busExpand (busExpandMixedParams lanes) = .ok (busExpandMixedDrawing lanes) := by
  rw [busExpandMixed_generate_clean lanes hv,busExpandMixed_drawing_clean lanes hn]

end Casper.Blocks
