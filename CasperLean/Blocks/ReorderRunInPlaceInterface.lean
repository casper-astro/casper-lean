/- Finite physical inputs and outputs of the original higher-order reorder. -/
import CasperLean.Blocks.ReorderRunInPlaceStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Physical input order: sync, enable, data. Only the requested prefix is
materialized by the actual `Netlist.out` interface. -/
def reorderInPlaceOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (inp 1),
    (List.range (T+1)).toArray.map (inp 2),
    (List.range (T+1)).toArray.map (inp 3)]

theorem reorderInPlaceOutInputs_sample (inp : ℕ → ℕ → Option TV)
    (T k t : ℕ) (hk : k < 3) (ht : t ≤ T) :
    ((reorderInPlaceOutInputs inp T)[k]?.bind (·[t]?)).getD none = inp (k+1) t := by
  interval_cases k <;> simp [reorderInPlaceOutInputs,show t < T+1 by omega]

/-- Every physical port is read from the original enclosing runner with the
same three input prefixes. No cycle or value equation is assumed here. -/
theorem reorderSyncInPlaceRaw_out_eq_run (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (reorderSyncInPlaceRaw map ml bl fl bramMap).out inp fuel n t =
      (((reorderSyncInPlaceRaw map ml bl fl bramMap).run
        (reorderInPlaceOutInputs inp t) t)[n-1]?.bind (·[t]?)).getD none := by
  cases bramMap <;> simp [Netlist.out,reorderSyncInPlaceRaw,reorderInPlaceOutInputs,
    show List.range 3 = [0,1,2] from rfl]

/-- Any graph returned by the successful source branch has this exact
physical interface to its generated library semantics. -/
theorem reorderSyncInPlace_out_eq_sem (map : List ℤ) (ml bl fl : ℕ)
    (bramMap : Bool) (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order)
    (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ)
    (nl : Netlist ReorderV)
    (hg : reorder (reorderSyncParams map ml bl fl bramMap) = .ok nl) :
    nl.out inp fuel n t =
      ((Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap))
        (reorderInPlaceOutInputs inp t) t)[n-1]?.bind (·[t]?)).getD none := by
  rw [reorderSyncInPlace_generate map ml bl fl bramMap order hN hpow horder ho] at hg ⊢
  cases Except.ok.inj hg
  exact reorderSyncInPlaceRaw_out_eq_run map ml bl fl bramMap inp fuel n t

end Casper.Blocks
