/- Intermediate tables and array support for positive successor replay. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccReady
import CasperLean.Blocks.ReorderRunInPlacePrefix
import CasperLean.Blocks.ReorderRunInPlacePositiveEquations
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def reorderInPlacePositiveSucc1 (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) : SDRTrace :=
  let e := reorderInPlaceExtra b
  let v := reorderInPlacePositiveExpected map ml bl fl b ins T s
  let at_ (f : ReorderInPlaceCycle → Option TV) (k : ℕ) :=
    f (reorderInPlacePositiveAt map ml bl fl b ins T k)
  ((v.set! 26 #[sdrPast T (s+1) (at_ (·.mux))]).set! (32+e)
    #[sdrPast T (s+1) (at_ (·.rom))]).set! (33+e) #[sdrPast T (s+1) (at_ (·.dnew))]

def reorderInPlacePositiveSucc2 (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) : SDRTrace :=
  let v := reorderInPlacePositiveExpected map ml bl fl b ins T (s+1)
  v.set! 16 #[sdrPast T s (fun k => (reorderInPlacePositiveAt map ml bl fl b ins T k).dout)]

@[simp] theorem reorderInPlacePositiveExpected_size (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) :
    (reorderInPlacePositiveExpected map ml bl fl b ins T s).size =
      34+reorderInPlaceExtra b := by
  simp [reorderInPlacePositiveExpected]

private theorem rip_getBang {α : Type} [Inhabited α] {a : Array α} {i : ℕ} {x : α}
    (h : a[i]? = some x) : a[i]! = x := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]

theorem reorderInPlacePositiveExpected_rows_bang (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ) :
    let v := reorderInPlacePositiveExpected map ml bl fl b ins T s
    let at_ (f : ReorderInPlaceCycle → Option TV) (k : ℕ) :=
      f (reorderInPlacePositiveAt map ml bl fl b ins T k)
    v[16]! = #[sdrPast T s (at_ (·.dout))] ∧
    v[17]! = #[sdrPast T s (at_ (·.addrRep))] ∧
    v[18]! = #[sdrPast T s (at_ (·.addrExpand))] ∧
    v[19]! = #[sdrPast T s (at_ (·.buf))] ∧
    v[26]! = #[sdrPast T s (at_ (·.mux))] ∧
    v[28]! = #[sdrPast T s (at_ (·.currentA)),sdrPast T s (at_ (·.currentB))] ∧
    v[29]! = #[sdrPast T s (at_ (·.term))] ∧
    v[32+reorderInPlaceExtra b]! = #[sdrPast T s (at_ (·.rom))] ∧
    v[33+reorderInPlaceExtra b]! = #[sdrPast T s (at_ (·.dnew))] := by
  have h := reorderInPlacePositiveExpected_rows map ml bl fl b ins T s
  dsimp only at h ⊢
  rcases h with ⟨h16,h17,h18,h19,h26,h28,h29,h32,h33⟩
  exact ⟨rip_getBang h16,rip_getBang h17,rip_getBang h18,rip_getBang h19,
    rip_getBang h26,rip_getBang h28,rip_getBang h29,rip_getBang h32,rip_getBang h33⟩

theorem reorderInPlacePast_getD (T bound s : ℕ) (f : ℕ → Option TV) (hs : s≤T) :
    ((sdrPast T bound f)[s]?).getD none = if s<bound then some (f s) else none := by
  have hb : s < (sdrPast T bound f).size := by simp; omega
  have h := sdrPast_get T bound s f hs
  rw [getElem!_pos (sdrPast T bound f) s hb] at h
  simp [Array.getElem?_eq_getElem hb,h]

end Casper.Blocks
