/- Frame identity, physical input service and enabled history. -/
import CasperLean.Blocks.BiplexCplxUnscramblerFamilyConfig
import CasperLean.Blocks.BiplexCplxUnscramblerFinalHistory
namespace Casper.BiplexCplxUnscrambler
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.FFT

/-- Event identity separates lane, frame half and lower address bits.  Values
never enter this type, so equal payloads cannot hide lost or duplicated events. -/
structure Event (s : Nat) where
  lane : Bool
  half : Bool
  low : Fin (2^s)

/-- Natural public time within a frame. -/
def eventTime {s : Nat} (e : Event s) : Nat :=
  (if e.half then 2^s else 0)+e.low.val

theorem eventTime_lt {s : Nat} (e : Event s) : eventTime e<2^(s+1) := by
  have hl := e.low.isLt
  have hp : 0<2^s := pow_pos (by decide) _
  cases h : e.half <;> simp [eventTime,h,pow_succ] <;> omega

theorem eventTime_mod {s : Nat} (e : Event s) : eventTime e%2^s=e.low.val := by
  cases h : e.half <;> simp [eventTime,h,Nat.mod_eq_of_lt e.low.isLt]

theorem eventTime_div {s : Nat} (e : Event s) :
    eventTime e/2^s=if e.half then 1 else 0 := by
  cases h : e.half <;>
    simp [eventTime,h,Nat.div_eq_of_lt e.low.isLt]

/-- Independent source-event specification: transpose lane and high time bit,
then reverse the remaining time bits. -/
def routeEvent {s : Nat} (e : Event s) : Event s :=
  ⟨e.half,e.lane,⟨reverseBits s e.low.val,reverseBits_lt s e.low.val⟩⟩

theorem routeEvent_involutive {s : Nat} (e : Event s) :
    routeEvent (routeEvent e)=e := by
  cases e with
  | mk lane half low =>
    simp only [routeEvent]
    congr 1
    exact Fin.ext (reverseBits_involutive s low.val low.isLt)

theorem routeEvent_injective (s : Nat) : Function.Injective (@routeEvent s) := by
  intro a b h
  have hh := congrArg (@routeEvent s) h
  simpa only [routeEvent_involutive] using hh

theorem routeEvent_surjective (s : Nat) : Function.Surjective (@routeEvent s) := by
  intro e
  exact ⟨routeEvent e,routeEvent_involutive e⟩

/-- Complete identity conservation, independently of every payload. -/
theorem routeEvent_bijective (s : Nat) : Function.Bijective (@routeEvent s) :=
  ⟨routeEvent_injective s,routeEvent_surjective s⟩

def sourceEventValue {s : Nat} (p : BiplexCplxUnscramblerP) (marker frame : Nat)
    (x y : Nat → Nat) (e : Event s) : Nat :=
  if e.lane then y (marker+1+frame*2^p.FFTSize+eventTime e)
  else x (marker+1+frame*2^p.FFTSize+eventTime e)

/-- Input-side service on a finite interval.  A synchronous block needs its
resolved constant enabled; an asynchronous block needs enabled source clocks.
No condition is imposed on any history before the marker. -/
structure Service (p : BiplexCplxUnscramblerP) (en : Nat → Bool)
    (marker T : Nat) : Prop where
  constant : p.async=false → p.syncEnableDefault=true
  enable : p.async=true → ∀ t, marker≤t → t≤T → en t=true

theorem child_reset_service (rst : Nat → Bool) (marker T t : Nat)
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u)
    (hm : marker+1≤t) (ht : t≤T) :
    childReset rst t=syncImpulse (marker+1) t := by
  have h := hr (t-1) (by omega) (by omega)
  simp [childReset,delayed,show 1≤t by omega,h,syncImpulse,
    show (t-1=marker) ↔ (t=marker+1) by omega]

theorem child_enable_service (p : BiplexCplxUnscramblerP) (en : Nat → Bool)
    (marker T t : Nat) (S : Service p en marker T)
    (hm : marker+1≤t) (ht : t≤T) : childEnable p en t=true := by
  cases ha : p.async
  · simp [childEnable,ha,S.constant ha]
  · simp [childEnable,ha,delayed,show 1≤t by omega,
      S.enable ha (t-1) (by omega) (by omega)]

/-- First- or final-barrel payload selection after a source-side serviced reset,
for either async mode. -/
theorem barrel_service_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (rst en : Nat → Bool) (x y : Nat → Nat) (marker T frame j : Nat)
    (hj : j<2^p.FFTSize)
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u)
    (he : p.async=true → ∀ u, marker<u → u≤T → en u=true)
    (q : Bool) (ht : marker+2+frame*2^p.FFTSize+j≤T) :
    bcuBarrelBits p rst en x y q (marker+2+frame*2^p.FFTSize+j)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p marker frame x y) j q := by
  have hpow : 2^p.FFTSize=2^(p.FFTSize-1)*2 := by
    calc
      2^p.FFTSize=2^(p.FFTSize-1+1) := by congr 1; omega
      _=2^(p.FFTSize-1)*2 := pow_succ _ _
  have hhalf : j/2^(p.FFTSize-1)<2 := Nat.div_lt_of_lt_mul (by simpa [hpow] using hj)
  have hmod : (frame*2^p.FFTSize+j)%2^p.FFTSize=j := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
  have hs := selector_after_service p hn rst en marker T (frame*2^p.FFTSize+j)
    hr he (by omega)
  simp only [bcuBarrelBits,delayed,show 1≤marker+2+frame*2^p.FFTSize+j by omega,
    ↓reduceIte,show marker+2+frame*2^p.FFTSize+j-1=marker+1+(frame*2^p.FFTSize+j) by omega,
    hs,hmod]
  cases q <;>
    simp [biplexUnscrambleFirst,bcuInputFrame,Nat.mod_eq_of_lt hhalf,Nat.add_assoc]

/-- A serviced suffix of the identity memory's independent enabled-event
history retains each recent source event at its exact chronological offset. -/
theorem history_serviced {α : Type} (d : Nat → α) (en : Nat → Bool) (start : Nat) :
    ∀ k j, j<k → (∀ u, start≤u → u<start+k → en u=true) →
      (Reorder.HW.hist d en (start+k))[j]?=some (d (start+k-1-j)) := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj he
    have hlast := he (start+k) (by omega) (by omega)
    rw [show start+(k+1)=(start+k)+1 by omega,Reorder.HW.hist,hlast]
    cases j with
    | zero => simp
    | succ j =>
      have h := ih j (by omega) (fun u hu hut => he u hu (by omega))
      simpa only [ite_true,List.getElem?_cons_succ,
        show start+k+1-1-(j+1)=start+k-1-j by omega] using h

/-- Event identities retain their frame as well as their lane and sample. -/
def routeFrameEvent {s : Nat} (e : Nat × Event s) : Nat × Event s :=
  (e.1,routeEvent e.2)

theorem routeFrameEvent_involutive {s : Nat} (e : Nat × Event s) :
    routeFrameEvent (routeFrameEvent e)=e := by
  cases e
  simp [routeFrameEvent,routeEvent_involutive]

theorem routeFrameEvent_bijective (s : Nat) : Function.Bijective (@routeFrameEvent s) := by
  constructor
  · intro a b h
    have hh := congrArg (@routeFrameEvent s) h
    simpa only [routeFrameEvent_involutive] using hh
  · intro e
    exact ⟨routeFrameEvent e,routeFrameEvent_involutive e⟩

end Casper.BiplexCplxUnscrambler
