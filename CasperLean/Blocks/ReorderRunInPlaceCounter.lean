/- The actual in-place source counter and its finite-address hardware meaning. -/
import CasperLean.Blocks.ReorderRunInPlaceStart
import CasperLean.Blocks.ReorderRunOrder2Counter
import CasperLean.Reorder.HW.InPlace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Original node 20 is scheduled before the current-map feedback replay. -/
def reorderInPlaceCounter (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderInPlacePort T (((reorderInPlaceStart map ml bl fl bramMap ins T)[20]!).getD #[]) 1

theorem reorderInPlaceCounter_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    reorderInPlaceCounter map ml bl fl bramMap ins T =
      reorderO1First T (runBlockStreams ins T
        (.counter {w:=Nat.log2 (map.length-1)+1,rst:=true,en:=true})
        [rsoInput ins T 0,rsoInput ins T 1]) := by
  cases bramMap <;> simp [reorderInPlaceCounter,reorderInPlaceStart,reorderInPlacePort,
    reorderInPlacePrims,reorderO1First,rsoInput]

private theorem rip_counter_trace (w : ℕ) (s e : ℕ → Bool)
    (xs : ℕ → List (Option TV)) (t : ℕ)
    (hx : ∀ u<t, xs u=[some (syncTV (s u)),some (syncTV (e u))]) :
    twiddleStageTwoCounterTrace {w:=w,rst:=true,en:=true} xs t =
      some ⟨{w:=w},twiddleStageTwoPhase w true s e t⟩ := by
  induction t with
  | zero => simp [twiddleStageTwoCounterTrace,Prim.initState,twiddleStageTwoPhase]
  | succ t ih =>
    rw [twiddleStageTwoCounterTrace,ih (fun u hu => hx u (by omega)),hx t (by omega)]
    cases hr : s t <;> cases he : e t <;>
      simp [Prim.stepState,twiddleStageTwoPhase,syncTV,hr,he]

/-- The actual counter reads the earlier sync/enable prefix, resets before
enabling, and wraps at the declared map-address width. -/
theorem reorderInPlaceCounter_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    (reorderInPlaceCounter map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},
        twiddleStageTwoPhase (Nat.log2 (map.length-1)+1) true s e t⟩ := by
  rw [reorderInPlaceCounter_stream]
  change (((runBlockStreams ins T
    (.counter {w:=Nat.log2 (map.length-1)+1,rst:=true,en:=true})
    [rsoInput ins T 0,rsoInput ins T 1])[0]?.bind (·[t]?)).getD none) = _
  rw [twiddleStageTwoCounter_sample _ ins T t ht]
  apply rip_counter_trace
  intro u hu
  simp [rsoInput_sample ins T 0 u (by omega),rsoInput_sample ins T 1 u (by omega),
    hs u (by omega),he u (by omega)]

/-- The source modulo counter equals the stock hardware model's address
counter when its width covers exactly the source map length. -/
theorem reorderInPlacePhase_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (hv : c.v=.stock) (t : ℕ) :
    twiddleStageTwoPhase (Nat.log2 (map.length-1)+1) true c.sync c.en t = (c.cnt t).val := by
  have hw : 2^(Nat.log2 (map.length-1)+1)=N := hpow.trans hLen
  induction t with
  | zero => simp [twiddleStageTwoPhase,Reorder.HW.Cfg.cnt_zero]
  | succ t ih =>
    have hasy : c.asy t=c.sync t := by
      simp [Reorder.HW.Cfg.asy,Reorder.addrSync,hv,Reorder.HW.Cfg.sync]
    rw [twiddleStageTwoPhase,Reorder.HW.Cfg.cnt_succ,ih,hw,hasy]
    cases hr : c.sync t <;> cases he : c.en t <;> simp [Reorder.cntNext,Reorder.incr_val]
    by_cases hl : (c.cnt t).val+1<N
    · simp [hl,Nat.mod_eq_of_lt hl]
    · have heq : (c.cnt t).val+1=N := by have := (c.cnt t).isLt; omega
      simp [heq]

/-- Node 20's real stream holds the pre-update hardware address state. -/
theorem reorderInPlaceCounter_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (ml bl fl : ℕ) (bramMap : Bool) (ins : Array (Array (Option TV))) (T : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (c.en u)))
    (t : ℕ) (ht : t≤T) :
    (reorderInPlaceCounter map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},(c.cnt t).val⟩ := by
  rw [reorderInPlaceCounter_value map ml bl fl bramMap ins T c.sync c.en hs he t ht,
    reorderInPlacePhase_hw c map hLen hpow hv t]

end Casper.Blocks
