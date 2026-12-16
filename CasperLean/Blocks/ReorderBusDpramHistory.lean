/- Cell history of the actual reorder dual-port RAM's sole write port. -/
import CasperLean.Blocks.ReorderBusDpramValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The latest actual write to cell `i` before cycle `t`, retaining its cycle
and masked data word. A zero enable or any missing A input is no write. -/
def reorderDpramLastWrite (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (i : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | t+1 =>
      match reorderDpramWriteEvent init ty fan ins t with
      | some (a,d) => if a = i then some (t,d) else reorderDpramLastWrite init ty fan ins i t
      | none => reorderDpramLastWrite init ty fan ins i t

/-- Every in-bounds cell equals its exact initializer word unless and until
its most recent actual write supplies a masked replacement. -/
theorem reorderDpramMemory_lastWrite (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (i t : ℕ) (hi : i < init.length) :
    (reorderDpramMemory init ty fan ins t)[i]! =
      ((reorderDpramLastWrite init ty fan ins i t).map Prod.snd).getD (init.getD i 0) := by
  induction t with
  | zero => simp [reorderDpramMemory,reorderDpramLastWrite,hi]
  | succ t ih =>
      rw [reorderDpramMemory,reorderDpramStep_event]
      cases he : reorderDpramWriteEvent init ty fan ins t with
      | none => simpa [reorderDpramLastWrite,he] using ih
      | some ad =>
          obtain ⟨a,d⟩ := ad
          by_cases hae : a = i
          · subst a
            rw [Array.getElem!_set!_self _ _ _ (by rw [reorderDpramMemory_size]; exact hi)]
            simp [reorderDpramLastWrite,he]
          · rw [Array.getElem!_set!_ne _ _ _ _ hae]
            simpa [reorderDpramLastWrite,he,hae] using ih

theorem reorderDpramMemory_unwritten (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (i t : ℕ) (hi : i < init.length)
    (h : reorderDpramLastWrite init ty fan ins i t = none) :
    (reorderDpramMemory init ty fan ins t)[i]! = init.getD i 0 := by
  simpa [h] using reorderDpramMemory_lastWrite init ty fan ins i t hi

theorem reorderDpramMemory_written (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (i t u d : ℕ) (hi : i < init.length)
    (h : reorderDpramLastWrite init ty fan ins i t = some (u,d)) :
    (reorderDpramMemory init ty fan ins t)[i]! = d := by
  simpa [h] using reorderDpramMemory_lastWrite init ty fan ins i t hi

/-- The selected write really occurred before the observation cycle. -/
theorem reorderDpramLastWrite_event (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (i t u d : ℕ)
    (h : reorderDpramLastWrite init ty fan ins i t = some (u,d)) :
    u < t ∧ reorderDpramWriteEvent init ty fan ins u = some (i,d) := by
  induction t with
  | zero => simp [reorderDpramLastWrite] at h
  | succ t ih =>
      simp only [reorderDpramLastWrite] at h
      cases he : reorderDpramWriteEvent init ty fan ins t with
      | none =>
          rw [he] at h
          obtain ⟨hlt,hw⟩ := ih h
          exact ⟨by omega,hw⟩
      | some ad =>
          obtain ⟨a,v⟩ := ad
          rw [he] at h
          by_cases hae : a = i
          · simp [hae] at h
            obtain ⟨rfl,rfl⟩ := h
            exact ⟨by omega,by simpa [hae] using he⟩
          · simp [hae] at h
            obtain ⟨hlt,hw⟩ := ih h
            exact ⟨by omega,hw⟩

/-- No later write to the same cell occurs before the observation cycle. -/
theorem reorderDpramLastWrite_no_later (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (i t u d : ℕ)
    (h : reorderDpramLastWrite init ty fan ins i t = some (u,d))
    (s : ℕ) (hus : u < s) (hst : s < t) (v : ℕ) :
    reorderDpramWriteEvent init ty fan ins s ≠ some (i,v) := by
  induction t generalizing u d s with
  | zero => omega
  | succ t ih =>
      simp only [reorderDpramLastWrite] at h
      cases he : reorderDpramWriteEvent init ty fan ins t with
      | none =>
          rw [he] at h
          by_cases hs : s = t
          · subst s; simp [he]
          · exact ih u d (by simpa using h) s hus (by omega)
      | some ad =>
          obtain ⟨a,w⟩ := ad
          rw [he] at h
          by_cases hae : a = i
          · simp [hae] at h
            obtain ⟨rfl,rfl⟩ := h
            omega
          · simp [hae] at h
            by_cases hs : s = t
            · subst s
              intro hc
              rw [he] at hc
              have : a = i := by exact (Prod.mk.inj (Option.some.inj hc)).1
              exact hae this
            · exact ih u d h s hus (by omega)

/-- The actual port-B sample reports the initializer or latest masked write
before its read cycle. The A inputs impose no presence condition. -/
theorem busDpramSem_B_lastWrite (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+bram ≤ T)
    (b : TV) (hb : reorderDpramInput ins 3 t = some b)
    (hdepth : 0 < init.length) :
    ((busDpramSem init ty bram fan ins T)[1]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,((reorderDpramLastWrite init ty fan ins (b.bits % init.length) t).map
        Prod.snd).getD (init.getD (b.bits % init.length) 0)⟩ := by
  rw [busDpramSem_B_value init ty bram fan ins T t ht b hb]
  have hi : b.bits % init.length < (reorderDpramMemory init ty fan ins t).size := by
    rw [reorderDpramMemory_size]
    exact Nat.mod_lt _ hdepth
  have hv := reorderDpramMemory_lastWrite init ty fan ins
    (b.bits % init.length) t (Nat.mod_lt _ hdepth)
  simpa [Array.getD_eq_getD_getElem?,hi] using hv

/-- The actual port-A sample has the same last-write rule, but is gated by its
delayed address and write-enable plus the undelayed data input. -/
theorem busDpramSem_A_lastWrite (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+bram ≤ T)
    (a d w : TV)
    (ha : reorderDpramDelay fan ins 0 t = some a)
    (hd : reorderDpramInput ins 1 t = some d)
    (hw : reorderDpramDelay fan ins 2 t = some w)
    (hdepth : 0 < init.length) :
    ((busDpramSem init ty bram fan ins T)[0]?.bind (·[t+bram]?)).getD none =
      some ⟨ty,((reorderDpramLastWrite init ty fan ins (a.bits % init.length) t).map
        Prod.snd).getD (init.getD (a.bits % init.length) 0)⟩ := by
  rw [busDpramSem_A_value init ty bram fan ins T t ht a d w ha hd hw]
  have hi : a.bits % init.length < (reorderDpramMemory init ty fan ins t).size := by
    rw [reorderDpramMemory_size]
    exact Nat.mod_lt _ hdepth
  have hv := reorderDpramMemory_lastWrite init ty fan ins
    (a.bits % init.length) t (Nat.mod_lt _ hdepth)
  simpa [Array.getD_eq_getD_getElem?,hi] using hv

end Casper.Blocks
