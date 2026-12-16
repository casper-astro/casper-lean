/- The source dual-port memory's pre-update state as a one-write hardware memory. -/
import CasperLean.Blocks.ReorderBusDpramHistory
import CasperLean.Reorder.HW.Prims

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Any total address/data/enable streams that encode the exact optional
source write events give the same pre-update memory cells as `Reorder.HW.mem`.
This bridge makes no claim that the other generic `Core.dpramSem` agrees. -/
theorem reorderDpramMemory_hwMem (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV)))
    (we : ℕ → Bool) (addr : ℕ → Fin init.length) (data : ℕ → ℕ)
    (hevent : ∀ t, reorderDpramWriteEvent init ty fan ins t =
      if we t then some ((addr t).val,data t) else none)
    (t : ℕ) (i : Fin init.length) :
    (reorderDpramMemory init ty fan ins t)[i.val]! =
      Reorder.HW.mem (fun a : Fin init.length => init.getD a.val 0) we addr data t i := by
  induction t with
  | zero => simp [reorderDpramMemory,Reorder.HW.mem,i.isLt]
  | succ t ih =>
      rw [reorderDpramMemory,reorderDpramStep_event,hevent,Reorder.HW.mem_succ]
      cases hw : we t with
      | false => simpa [hw] using ih
      | true =>
          simp only [↓reduceIte]
          by_cases ha : addr t = i
          · subst i
            rw [Array.getElem!_set!_self _ _ _
              (by rw [reorderDpramMemory_size]; exact (addr t).isLt)]
            simp [Function.update_self]
          · have hne : (addr t).val ≠ i.val := by
              intro h
              exact ha (Fin.ext h)
            rw [Array.getElem!_set!_ne _ _ _ _ hne]
            simp [Function.update_of_ne (Ne.symm ha),ih]

/-- A missing or disabled source write is totalized to `false`. -/
def reorderDpramHwEnable (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) : Bool :=
  (reorderDpramWriteEvent init ty fan ins t).isSome

/-- The arbitrary address in a disabled cycle is zero; enabled addresses are
the source address modulo the exact initializer depth. -/
def reorderDpramHwAddr (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (hdepth : 0 < init.length) (t : ℕ) :
    Fin init.length :=
  ⟨((reorderDpramWriteEvent init ty fan ins t).map Prod.fst).getD 0 % init.length,
    Nat.mod_lt _ hdepth⟩

/-- The arbitrary data in a disabled cycle is zero; enabled data is already
masked to the source output width. -/
def reorderDpramHwData (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) : ℕ :=
  ((reorderDpramWriteEvent init ty fan ins t).map Prod.snd).getD 0

theorem reorderDpramWriteEvent_addr_lt (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (hdepth : 0 < init.length)
    (t a d : ℕ) (h : reorderDpramWriteEvent init ty fan ins t = some (a,d)) :
    a < init.length := by
  cases ha : reorderDpramDelay fan ins 0 t with
  | none => simp [reorderDpramWriteEvent,ha] at h
  | some av =>
      cases hd : reorderDpramInput ins 1 t with
      | none => simp [reorderDpramWriteEvent,ha,hd] at h
      | some dv =>
          cases hw : reorderDpramDelay fan ins 2 t with
          | none => simp [reorderDpramWriteEvent,ha,hd,hw] at h
          | some wv =>
              by_cases he : wv.bits != 0
              · simp [reorderDpramWriteEvent,ha,hd,hw,he] at h
                obtain ⟨rfl,_⟩ := h
                exact Nat.mod_lt _ hdepth
              · simp [reorderDpramWriteEvent,ha,hd,hw,he] at h

theorem reorderDpramHwEvent (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (hdepth : 0 < init.length) (t : ℕ) :
    reorderDpramWriteEvent init ty fan ins t =
      if reorderDpramHwEnable init ty fan ins t then
        some ((reorderDpramHwAddr init ty fan ins hdepth t).val,
          reorderDpramHwData init ty fan ins t) else none := by
  cases he : reorderDpramWriteEvent init ty fan ins t with
  | none => simp [reorderDpramHwEnable,he]
  | some ad =>
      obtain ⟨a,d⟩ := ad
      have ha := reorderDpramWriteEvent_addr_lt init ty fan ins hdepth t a d he
      simp [reorderDpramHwEnable,reorderDpramHwAddr,reorderDpramHwData,he,
        Nat.mod_eq_of_lt ha]

/-- For nonempty exact initializer memory, the actual optional source write
trace is a totalized one-write `Reorder.HW.mem` trace at every cycle. -/
theorem reorderDpramMemory_hwMem_actual (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (hdepth : 0 < init.length)
    (t : ℕ) (i : Fin init.length) :
    (reorderDpramMemory init ty fan ins t)[i.val]! =
      Reorder.HW.mem (fun a : Fin init.length => init.getD a.val 0)
        (reorderDpramHwEnable init ty fan ins)
        (reorderDpramHwAddr init ty fan ins hdepth)
        (reorderDpramHwData init ty fan ins) t i := by
  exact reorderDpramMemory_hwMem init ty fan ins _ _ _
    (reorderDpramHwEvent init ty fan ins hdepth) t i

/-- The actual delayed B output is a pre-update read from the one-write
hardware memory at its independent current B address. -/
theorem busDpramSem_B_hwMem (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (hdepth : 0 < init.length)
    (T t : ℕ) (ht : t+bram ≤ T) (b : TV)
    (hb : reorderDpramInput ins 3 t = some b) :
    ((busDpramSem init ty bram fan ins T)[1]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,Reorder.HW.mem (fun a : Fin init.length => init.getD a.val 0)
        (reorderDpramHwEnable init ty fan ins)
        (reorderDpramHwAddr init ty fan ins hdepth)
        (reorderDpramHwData init ty fan ins) t
        ⟨b.bits % init.length,Nat.mod_lt _ hdepth⟩⟩ := by
  rw [busDpramSem_B_value init ty bram fan ins T t ht b hb]
  have hi : b.bits % init.length < (reorderDpramMemory init ty fan ins t).size := by
    rw [reorderDpramMemory_size]
    exact Nat.mod_lt _ hdepth
  have hm := reorderDpramMemory_hwMem_actual init ty fan ins hdepth t
    ⟨b.bits % init.length,Nat.mod_lt _ hdepth⟩
  simpa [Array.getD_eq_getD_getElem?,hi] using hm

/-- The actual delayed A output is the same pre-update hardware memory,
with its separate delayed-address and current-data presence gate. -/
theorem busDpramSem_A_hwMem (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (hdepth : 0 < init.length)
    (T t : ℕ) (ht : t+bram ≤ T) (a d w : TV)
    (ha : reorderDpramDelay fan ins 0 t = some a)
    (hd : reorderDpramInput ins 1 t = some d)
    (hw : reorderDpramDelay fan ins 2 t = some w) :
    ((busDpramSem init ty bram fan ins T)[0]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,Reorder.HW.mem (fun a : Fin init.length => init.getD a.val 0)
        (reorderDpramHwEnable init ty fan ins)
        (reorderDpramHwAddr init ty fan ins hdepth)
        (reorderDpramHwData init ty fan ins) t
        ⟨a.bits % init.length,Nat.mod_lt _ hdepth⟩⟩ := by
  rw [busDpramSem_A_value init ty bram fan ins T t ht a d w ha hd hw]
  have hi : a.bits % init.length < (reorderDpramMemory init ty fan ins t).size := by
    rw [reorderDpramMemory_size]
    exact Nat.mod_lt _ hdepth
  have hm := reorderDpramMemory_hwMem_actual init ty fan ins hdepth t
    ⟨a.bits % init.length,Nat.mod_lt _ hdepth⟩
  simpa [Array.getD_eq_getD_getElem?,hi] using hm

end Casper.Blocks
