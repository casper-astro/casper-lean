/- Actual order-two reorder source counter and its HW modulo-2N state. -/
import CasperLean.Blocks.ReorderRunSyncSemHW
import CasperLean.Blocks.TwiddleStageTwoCounter

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

def rdoCounter (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO2First T ((reorderO2Table map ml bl fl bramMap ins T)[17]!)

theorem rdoCounter_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoCounter map ml bl fl bramMap ins T =
      reorderO2First T (runBlockStreams ins T
        (.counter {w:=Nat.log2 (map.length-1)+2,rst:=true,en:=true})
        [rsoInput ins T 0,rsoInput ins T 1]) := by
  simp [rdoCounter,reorderO2Table,reorderO2First,reorderO1First,rsoInput,
    runPrim,reorderSyncO2Raw]

private theorem rdoCounter_trace (w : ℕ) (s e : ℕ → Bool)
    (xs : ℕ → List (Option TV)) (t : ℕ)
    (hx : ∀ u<t, xs u=[some (syncTV (s u)),some (syncTV (e u))]) :
    twiddleStageTwoCounterTrace {w:=w,rst:=true,en:=true} xs t =
      some ⟨{w:=w},twiddleStageTwoPhase w true s e t⟩ := by
  induction t with
  | zero => simp [twiddleStageTwoCounterTrace,Prim.initState,twiddleStageTwoPhase]
  | succ t ih =>
    have hp := ih (fun u hu => hx u (by omega))
    rw [twiddleStageTwoCounterTrace,hp,hx t (by omega)]
    cases hr : s t <;> cases he : e t <;>
      simp [Prim.stepState,twiddleStageTwoPhase,syncTV,hr,he]

theorem rdoCounter_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    (rdoCounter map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+2},
        twiddleStageTwoPhase (Nat.log2 (map.length-1)+2) true s e t⟩ := by
  rw [rdoCounter_stream]
  change (((runBlockStreams ins T
      (.counter {w:=Nat.log2 (map.length-1)+2,rst:=true,en:=true})
      [rsoInput ins T 0,rsoInput ins T 1])[0]?.bind (·[t]?)).getD none) = _
  rw [twiddleStageTwoCounter_sample _ ins T t ht]
  apply rdoCounter_trace
  intro u hu
  simp [rsoInput_sample ins T 0 u (by omega),rsoInput_sample ins T 1 u (by omega),
    hs u (by omega),he u (by omega)]

theorem rdoPhase_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (hv : c.v=.stock) (t : ℕ) :
    twiddleStageTwoPhase (Nat.log2 (map.length-1)+2) true c.sync c.en t = c.ctr2 t := by
  have hw : 2^(Nat.log2 (map.length-1)+2)=2*N := by
    rw [show Nat.log2 (map.length-1)+2=(Nat.log2 (map.length-1)+1)+1 by omega,
      pow_succ,hpow,hLen]
    omega
  induction t with
  | zero => rfl
  | succ t ih =>
    have hasy : c.asy t=c.sync t := by
      simp [Reorder.HW.Cfg.asy,Reorder.addrSync,hv,Reorder.HW.Cfg.sync]
    rw [twiddleStageTwoPhase,Reorder.HW.Cfg.ctr2,ih,hw,hasy]
    cases c.sync t <;> cases c.en t <;> simp

/-- The original source Counter block holds the HW pre-update 2N state. -/
theorem reorderO2Counter_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (hv : c.v=.stock)
    (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (t : ℕ) (ht : t≤T) :
    (rdoCounter map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+2},c.ctr2 t⟩ := by
  rw [rdoCounter_value map ml bl fl bramMap ins T c.sync c.en hs he t ht,
    rdoPhase_hw c map hLen hpow hv t]

end Casper.Blocks
