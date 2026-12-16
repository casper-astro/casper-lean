/- Positive-map-latency causal data semantics of the generated in-place reorder. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveProofs
import CasperLean.Blocks.ReorderRunInPlaceInterface

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The successful source initializer executes the independently defined
causal history, including missing and changing-type input samples. -/
theorem reorderSyncInPlace_sem_positive (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some order) (ho : 2<order)
    (hml : 0 < ml) (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl b)) ins T=
      reorderInPlacePositiveOutputs map ml bl fl b ins T := by
  rw [reorderSyncInPlace_generate map ml bl fl b order hN hpow horder ho]
  exact reorderSyncInPlaceRaw_run_positive map ml bl fl b ins T hml

/-- The physical data stream equals the causal RAM/ROM/register recurrence
at every cycle of the finite input horizon; no data-presence premise is needed. -/
theorem reorderSyncInPlace_sem_positive_data (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some order) (ho : 2<order)
    (hml : 0 < ml) (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t≤T) :
    ((Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl b)) ins T)[2]?.bind
      (·[t]?)).getD none=(reorderInPlacePositiveAt map ml bl fl b ins T t).dout := by
  rw [reorderSyncInPlace_generate map ml bl fl b order hN hpow horder ho]
  exact reorderSyncInPlaceRaw_run_positive_data map ml bl fl b ins T t hml ht

/-- Physical port three of the returned source netlist has the same causal
data recurrence on its actual three input prefixes. -/
theorem reorderSyncInPlace_out_positive_data (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some order) (ho : 2<order)
    (hml : 0 < ml) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (nl : Netlist ReorderV)
    (hg : reorder (reorderSyncParams map ml bl fl b)=.ok nl) :
    nl.out inp fuel 3 t=
      (reorderInPlacePositiveAt map ml bl fl b (reorderInPlaceOutInputs inp t) t t).dout := by
  rw [reorderSyncInPlace_out_eq_sem map ml bl fl b order hN hpow horder ho inp fuel 3 t nl hg]
  exact reorderSyncInPlace_sem_positive_data map ml bl fl b order hN hpow horder ho hml
    fuel t t (reorderInPlaceOutInputs inp t) (Nat.le_refl t)

end Casper.Blocks
