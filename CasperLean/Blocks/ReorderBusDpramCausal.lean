/- Exact write and read dependencies of the source dual-port RAM's B output. -/
import CasperLean.Blocks.ReorderBusDpramTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Memory before cycle `t` uses only the three A-side input streams at cycles
strictly before `t`; the B address stream is absent from the recurrence. -/
theorem reorderDpramMemory_write_prefix (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins other : Array (Array (Option TV))) (t : ℕ)
    (H : ∀ j<3, ∀ s<t, reorderDpramInput ins j s = reorderDpramInput other j s) :
    reorderDpramMemory init ty fan ins t = reorderDpramMemory init ty fan other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [reorderDpramMemory,reorderDpramMemory]
      rw [ih (fun j hj s hs => H j hj s (by omega))]
      unfold reorderDpramStep
      rw [reorderDpramDelay_prefix fan ins other t 0 t (by omega)
            (fun s hs => H 0 (by omega) s (by omega)),
          H 1 (by omega) t (by omega),
          reorderDpramDelay_prefix fan ins other t 2 t (by omega)
            (fun s hs => H 2 (by omega) s (by omega))]

/-- The source port-B read at cycle `t` needs A-side writes only at cycles
strictly before `t`, plus its own current address. It does not read any A-side
inputs at cycle `t`, or B addresses at earlier cycles. -/
theorem reorderDpramReadB_causal (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins other : Array (Array (Option TV))) (t : ℕ)
    (Hwrite : ∀ j<3, ∀ s<t,
      reorderDpramInput ins j s = reorderDpramInput other j s)
    (Haddr : reorderDpramInput ins 3 t = reorderDpramInput other 3 t) :
    reorderDpramReadB init ty fan ins t = reorderDpramReadB init ty fan other t := by
  simp [reorderDpramReadB,reorderDpramReadBFrom,
    reorderDpramMemory_write_prefix init ty fan ins other t Hwrite,Haddr]

/-- At the actual BRAM output clock `t+bram`, port B depends on A-side
inputs only before `t` and on its independent B address at `t`. This statement
uses the genuine source `busDpramSem` for either horizon. -/
theorem busDpramSem_B_causal (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins other : Array (Array (Option TV))) (T T' t : ℕ)
    (ht : t+bram ≤ T) (ht' : t+bram ≤ T')
    (Hwrite : ∀ j<3, ∀ s<t,
      reorderDpramInput ins j s = reorderDpramInput other j s)
    (Haddr : reorderDpramInput ins 3 t = reorderDpramInput other 3 t) :
    ((busDpramSem init ty bram fan ins T)[1]?.bind (·[t+bram]?)).getD none =
      ((busDpramSem init ty bram fan other T')[1]?.bind (·[t+bram]?)).getD none := by
  rw [busDpramSem_sample init ty bram fan ins T 1 (t+bram) (by omega) ht,
      busDpramSem_sample init ty bram fan other T' 1 (t+bram) (by omega) ht']
  simpa [reorderDpramOutput,show t+bram-bram=t by omega] using
    reorderDpramReadB_causal init ty fan ins other t Hwrite Haddr

/-- With positive BRAM latency, even the B address at the physical output
clock is irrelevant: equality of the strict past suffices. -/
theorem busDpramSem_B_strict_past (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins other : Array (Array (Option TV))) (T T' t : ℕ)
    (hbram : 0 < bram) (ht : t ≤ T) (ht' : t ≤ T')
    (H : ∀ j<4, ∀ s<t,
      reorderDpramInput ins j s = reorderDpramInput other j s) :
    ((busDpramSem init ty bram fan ins T)[1]?.bind (·[t]?)).getD none =
      ((busDpramSem init ty bram fan other T')[1]?.bind (·[t]?)).getD none := by
  by_cases hstartup : t < bram
  · rw [busDpramSem_sample init ty bram fan ins T 1 t (by omega) ht,
        busDpramSem_sample init ty bram fan other T' 1 t (by omega) ht']
    simp [reorderDpramOutput,hstartup]
  · have heq : t-bram+bram=t := by omega
    simpa only [heq] using busDpramSem_B_causal init ty bram fan ins other T T'
      (t-bram) (by omega) (by omega)
      (fun j hj s hs => H j (by omega) s (by omega))
      (H 3 (by omega) (t-bram) (by omega))

end Casper.Blocks
