/- Represented address/sign-control cones. The unsigned add operation below is
   an explicit interpreted vendor-IP contract, not a proof of that IP. -/
import CasperLean.Migration.M2025a.ReadCone

namespace Casper.Migration.M2025a

inductive PhaseBit
  | input (bit : Nat)
  | constant (value : Bool)
  | addBit (a0 a1 a2 b0 b1 b2 : PhaseBit) (bit : Nat)
  deriving Repr, DecidableEq

def PhaseBit.eval (theta : Nat) : PhaseBit → Nat
  | .input bit => bitAt theta bit
  | .constant v => if v then 1 else 0
  | .addBit a0 a1 a2 b0 b1 b2 bit =>
      bitAt (a0.eval theta + 2*a1.eval theta + 4*a2.eval theta +
        (b0.eval theta + 2*b1.eval theta + 4*b2.eval theta)) bit

/-- Both FDE and behavioral positive-edge DFFE represent one enabled register.
`kind=0` denotes FDE; `kind=1` denotes a DFFE with positive clock/enable polarity.
The extractor retains the original cell name and DFFE polarity/INIT evidence. -/
inductive PhasePipe
  | comb (value : PhaseBit)
  | reg (kind init clock : Nat) (ce : Bool) (d : PhasePipe)
  deriving Repr, DecidableEq

def phaseDelay : Nat → (Nat → Nat) → Nat → Nat
  | 0, f, t => f t
  | _+1, _, 0 => 0
  | n+1, f, t+1 => phaseDelay n f t

def PhasePipe.run (theta : Nat → Nat) (rise : Nat → Nat → Bool) : PhasePipe → Nat → Option Nat
  | .comb value, t => some (value.eval (theta t))
  | .reg _ init _ _ _, 0 => some (init % 2)
  | .reg kind init clock ce d, t+1 =>
      if ce && rise clock t then d.run theta rise t
      else (PhasePipe.reg kind init clock ce d).run theta rise t
termination_by pipe t => (t, sizeOf pipe)

def PhasePipe.decode : PhasePipe → Option (Nat × PhaseBit)
  | .comb value => some (0,value)
  | .reg kind init clock ce d =>
      if kind ≤ 1 && init = 0 && clock = 0 && ce then
        d.decode.map (fun (lat,value) => (lat+1,value))
      else none

theorem PhasePipe.decode_sound (pipe : PhasePipe) (lat : Nat) (value : PhaseBit)
    (ok : pipe.decode = some (lat,value)) (theta : Nat → Nat)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    pipe.run theta rise t = some (phaseDelay lat (fun s => value.eval (theta s)) t) := by
  induction pipe generalizing lat value t with
  | comb v =>
      simp only [decode, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp [run,phaseDelay]
  | reg kind init clock ce d ih =>
      simp only [decode] at ok
      split at ok
      · rename_i h
        have h' : kind ≤ 1 ∧ init = 0 ∧ clock = 0 ∧ ce = true := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
        obtain ⟨_,rfl,rfl,rfl⟩ := h'
        cases hd : d.decode with
        | none => simp [hd] at ok
        | some pair =>
          obtain ⟨n,v⟩ := pair
          simp only [hd,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨rfl,rfl⟩ := ok
          cases t with
          | zero => simp [run,phaseDelay]
          | succ t => simpa [run,phaseDelay,clock0] using ih n v hd t
      · contradiction

theorem phaseDelay_eq (n : Nat) (f : Nat → Nat) (t : Nat) :
    phaseDelay n f t = if n ≤ t then f (t-n) else 0 := by
  induction n generalizing t with
  | zero => simp [phaseDelay]
  | succ n ih =>
      cases t with
      | zero => simp [phaseDelay]
      | succ t => simpa [phaseDelay] using ih t

theorem phaseDelay_congr (n : Nat) (f g : Nat → Nat) (h : ∀ t, f t = g t) (t : Nat) :
    phaseDelay n f t = phaseDelay n g t := by
  simp only [phaseDelay_eq]
  split <;> simp_all

#print axioms PhasePipe.decode_sound

end Casper.Migration.M2025a
