import CasperLean.Blocks.BiplexCplxUnscramblerOrder2Values
import CasperLean.Blocks.BiplexCplxUnscramblerSmallChild
import CasperLean.Blocks.BiplexCplxUnscramblerSyncValues

namespace Casper.BiplexCplxUnscrambler
open Casper.Blocks Casper.HW Casper.HW.Netlist

/-- Legal fixed-type physical input prefixes.  These premises constrain inputs
only; no generated child output or desired behavior is assumed. -/
structure InputPrefix (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : Nat) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat) : Prop where
  sync : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s))
  enable : p.async=true → ∀ s ≤ T,
    (ins[3]?.bind (·[s]?)).getD none=some (syncTV (en s))
  left : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩
  right : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩

/-- The first barrel's ungated sync register. -/
def childReset (rst : Nat → Bool) : Nat → Bool := delayed 1 false rst

/-- The first barrel's valid register, or the source's effective constant. -/
def childEnable (p : BiplexCplxUnscramblerP) (en : Nat → Bool) : Nat → Bool :=
  if p.async then delayed 1 false en else fun _ => p.syncEnableDefault

theorem word_delay (d : Nat) (b : Nat → Bool) (t : Nat) :
    delayed d 0 (fun s => if b s then 1 else 0) t =
      if delayed d false b t then 1 else 0 := by
  by_cases h : d≤t <;> simp [delayed,h]

theorem enable_type (p : BiplexCplxUnscramblerP) :
    bcuReorderEnableTy p {w:=1,bool:=true}={w:=1,bool:=true} := by
  cases h : p.async <;> simp [bcuReorderEnableTy,h]

theorem enable_word (p : BiplexCplxUnscramblerP) (en : Nat → Bool) (t : Nat) :
    bcuReorderEnableBits p en t=if childEnable p en t then 1 else 0 := by
  cases h : p.async <;> simp [bcuReorderEnableBits,childEnable,h,word_delay]

theorem first_sync (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : Nat) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (bcurAt (bcurBarrel0 p ins T) T 0)[t]?.getD none=
      some (syncTV (childReset rst t)) := by
  have h := bcurBarrel0_sync p ins T {w:=1,bool:=true}
    (fun s => if rst s then 1 else 0) (by simpa [syncTV] using H.sync) t ht
  rw [word_delay] at h
  exact h

theorem first_enable (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : Nat) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (if p.async then bcurAt (bcurBarrel0 p ins T) T 3
      else bcurAt (bcurEnableConst p ins T) T 0)[t]?.getD none=
      some (syncTV (childEnable p en t)) := by
  have h := bcurReorder_enable_value p ins T {w:=1,bool:=true} en
    (by simpa [syncTV] using H.enable) t ht
  simpa only [enable_type,enable_word,syncTV] using h

/-- Explicit source-side legal inputs exist for every positive configuration and
every choice of data and control histories. -/
def inputWitness (T : Nat) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat) :
    Array BcuStream :=
  #[(Array.range (T+1)).map (fun s => some ⟨ty,x s⟩),
    (Array.range (T+1)).map (fun s => some ⟨ty,y s⟩),
    (Array.range (T+1)).map (fun s => some (syncTV (rst s))),
    (Array.range (T+1)).map (fun s => some (syncTV (en s)))]

theorem input_witness_legal (p : BiplexCplxUnscramblerP) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat) :
    InputPrefix p (inputWitness T ty rst en x y) T ty rst en x y := by
  constructor
  · intro s hs
    simp [inputWitness,show s<T+1 by omega]
  · intro _ s hs
    simp [inputWitness,show s<T+1 by omega]
  · intro s hs
    simp [inputWitness,show s<T+1 by omega]
  · intro s hs
    simp [inputWitness,show s<T+1 by omega]

end Casper.BiplexCplxUnscrambler
