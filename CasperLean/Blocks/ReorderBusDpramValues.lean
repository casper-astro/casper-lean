/- Local typed reads and writes of the actual reorder dual-port RAM. -/
import CasperLean.Blocks.ReorderBusDpramTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- One actual port-A write event. The address is modulo the exact initializer
length; the data word is masked to the declared output width. Missing A inputs
or a zero write enable yield no event. -/
def reorderDpramWriteEvent (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) : Option (ℕ × ℕ) :=
  match reorderDpramDelay fan ins 0 t, reorderDpramInput ins 1 t,
      reorderDpramDelay fan ins 2 t with
  | some a, some d, some w =>
      if w.bits != 0 then some (a.bits % init.length,d.bits % 2^ty.w) else none
  | _,_,_ => none

theorem reorderDpramStep_event (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (mem : Array ℕ) :
    reorderDpramStep init ty fan ins t mem =
      match reorderDpramWriteEvent init ty fan ins t with
      | some (a,d) => mem.set! a d
      | none => mem := by
  unfold reorderDpramStep reorderDpramWriteEvent
  cases reorderDpramDelay fan ins 0 t <;>
    cases reorderDpramInput ins 1 t <;>
    cases reorderDpramDelay fan ins 2 t <;> simp
  all_goals split_ifs <;> simp_all

theorem reorderDpramStep_size (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (mem : Array ℕ) :
    (reorderDpramStep init ty fan ins t mem).size = mem.size := by
  rw [reorderDpramStep_event]
  cases h : reorderDpramWriteEvent init ty fan ins t with
  | none => simp
  | some ad => cases ad; simp [Array.size_setIfInBounds]

/-- The source memory keeps exactly one cell for each initializer entry. -/
theorem reorderDpramMemory_size (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) :
    (reorderDpramMemory init ty fan ins t).size = init.length := by
  induction t with
  | zero => simp [reorderDpramMemory]
  | succ t ih =>
      simpa [reorderDpramMemory,reorderDpramStep_size] using ih

/-- Port A sees the old memory cell only when its delayed address, current
data and delayed write enable are all present. -/
theorem reorderDpramReadA_value (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (a d w : TV)
    (ha : reorderDpramDelay fan ins 0 t = some a)
    (hd : reorderDpramInput ins 1 t = some d)
    (hw : reorderDpramDelay fan ins 2 t = some w) :
    reorderDpramReadA init ty fan ins t =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (a.bits % init.length) 0⟩ := by
  simp [reorderDpramReadA,reorderDpramReadAFrom,ha,hd,hw]

/-- Port B's old-cell read is independent of all three port-A inputs. -/
theorem reorderDpramReadB_value (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (b : TV)
    (hb : reorderDpramInput ins 3 t = some b) :
    reorderDpramReadB init ty fan ins t =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (b.bits % init.length) 0⟩ := by
  simp [reorderDpramReadB,reorderDpramReadBFrom,hb]

theorem reorderDpramReadB_missing (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ)
    (hb : reorderDpramInput ins 3 t = none) :
    reorderDpramReadB init ty fan ins t = none := by
  simp [reorderDpramReadB,reorderDpramReadBFrom,hb]

/-- At a same-address A-write/B-read collision, both reads use the pre-write
cell and the next memory receives the masked data word. -/
theorem reorderDpram_collision (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (a d w b : TV)
    (ha : reorderDpramDelay fan ins 0 t = some a)
    (hd : reorderDpramInput ins 1 t = some d)
    (hw : reorderDpramDelay fan ins 2 t = some w)
    (hb : reorderDpramInput ins 3 t = some b)
    (hwe : w.bits ≠ 0) (haddr : a.bits % init.length = b.bits % init.length)
    (hdepth : 0 < init.length) :
    reorderDpramReadA init ty fan ins t =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (a.bits % init.length) 0⟩ ∧
    reorderDpramReadB init ty fan ins t =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (a.bits % init.length) 0⟩ ∧
    (reorderDpramMemory init ty fan ins (t+1)).getD (a.bits % init.length) 0 =
      d.bits % 2^ty.w := by
  constructor
  · exact reorderDpramReadA_value init ty fan ins t a d w ha hd hw
  constructor
  · simpa [haddr] using reorderDpramReadB_value init ty fan ins t b hb
  · have hi : a.bits % init.length < (reorderDpramMemory init ty fan ins t).size := by
      rw [reorderDpramMemory_size]
      exact Nat.mod_lt _ hdepth
    simp [reorderDpramMemory,reorderDpramStep_event,reorderDpramWriteEvent,
      ha,hd,hw,hwe,Array.getD_eq_getD_getElem?,hi]

/-- Actual port A at its BRAM output clock: its address and enable are front
registered, but the data word is sampled at the undelayed read cycle. -/
theorem busDpramSem_A_value (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+bram ≤ T)
    (a d w : TV)
    (ha : reorderDpramDelay fan ins 0 t = some a)
    (hd : reorderDpramInput ins 1 t = some d)
    (hw : reorderDpramDelay fan ins 2 t = some w) :
    ((busDpramSem init ty bram fan ins T)[0]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (a.bits % init.length) 0⟩ := by
  rw [busDpramSem_sample init ty bram fan ins T 0 (t+bram) (by omega) ht]
  simpa [reorderDpramOutput,show t+bram-bram=t by omega] using
    reorderDpramReadA_value init ty fan ins t a d w ha hd hw

/-- Actual port B uses its own current address and the pre-update memory,
regardless of the presence or type of the port-A inputs. -/
theorem busDpramSem_B_value (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+bram ≤ T) (b : TV)
    (hb : reorderDpramInput ins 3 t = some b) :
    ((busDpramSem init ty bram fan ins T)[1]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (b.bits % init.length) 0⟩ := by
  rw [busDpramSem_sample init ty bram fan ins T 1 (t+bram) (by omega) ht]
  simpa [reorderDpramOutput,show t+bram-bram=t by omega] using
    reorderDpramReadB_value init ty fan ins t b hb

/-- An absent delayed A address suppresses only A's read; B can still return
its typed old memory word at the same output clock. -/
theorem busDpramSem_B_independent_A (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+bram ≤ T) (b : TV)
    (ha : reorderDpramDelay fan ins 0 t = none)
    (hb : reorderDpramInput ins 3 t = some b) :
    ((busDpramSem init ty bram fan ins T)[0]?.bind (·[t+bram]?)).getD none = none ∧
    ((busDpramSem init ty bram fan ins T)[1]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (b.bits % init.length) 0⟩ := by
  constructor
  · rw [busDpramSem_sample init ty bram fan ins T 0 (t+bram) (by omega) ht]
    simp [reorderDpramOutput,reorderDpramReadA,reorderDpramReadAFrom,ha,
      show t+bram-bram=t by omega]
  · exact busDpramSem_B_value init ty bram fan ins T t ht b hb

/-- Both actual output ports read the old cell on a same-address A write;
the masked write becomes visible in memory at the next cycle. -/
theorem busDpramSem_collision (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+bram ≤ T)
    (a d w b : TV)
    (ha : reorderDpramDelay fan ins 0 t = some a)
    (hd : reorderDpramInput ins 1 t = some d)
    (hw : reorderDpramDelay fan ins 2 t = some w)
    (hb : reorderDpramInput ins 3 t = some b)
    (hwe : w.bits ≠ 0) (haddr : a.bits % init.length = b.bits % init.length)
    (hdepth : 0 < init.length) :
    ((busDpramSem init ty bram fan ins T)[0]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (a.bits % init.length) 0⟩ ∧
    ((busDpramSem init ty bram fan ins T)[1]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,(reorderDpramMemory init ty fan ins t).getD (a.bits % init.length) 0⟩ ∧
    (reorderDpramMemory init ty fan ins (t+1)).getD (a.bits % init.length) 0 =
      d.bits % 2^ty.w := by
  obtain ⟨_,_,hm⟩ := reorderDpram_collision init ty fan ins t a d w b
    ha hd hw hb hwe haddr hdepth
  exact ⟨busDpramSem_A_value init ty bram fan ins T t ht a d w ha hd hw,
    by simpa [haddr] using busDpramSem_B_value init ty bram fan ins T t ht b hb,hm⟩

end Casper.Blocks
