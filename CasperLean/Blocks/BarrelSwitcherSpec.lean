import CasperLean.Blocks.BarrelSwitcherModel
import CasperLean.Blocks.BarrelSwitcherArithmetic

/-!
# Independent closed-form barrel-switcher specification

This module imports the model only for its data types (`Config`, `Input`,
`State`, `Output`, `dvalidOf`). No definition here mentions `step`, `run`,
`output`, `mux2`, a slice bit, a stride, a stage input or the proof-side stage
offsets; the source checker enforces that list of identifiers. The fields
`init.mux` and `init.selDelay` are read only as the explicitly supplied initial
register contents, never as computed state.

At clock `t ≥ n` output lane `l` is input lane `(l + s) mod 2^n` of clock
`t - n`, where `s` is the top `n` bits of that clock's `w`-bit `sel` word.
Before clock `n` the outputs are the explicitly supplied initial register
contents: the frame initially held at stage `n - t`, rotated by the low `t` bits
of the selector field held with it in `Delay<n-t>`. `sync_out` and `dvalid`
are `sync_in` and `en` delayed by exactly `n` clocks, also from explicit
initial contents.
-/

namespace Casper.Blocks.BarrelSwitcher

/-- The rotation amount read from a `sel` word: its top `n` bits as a `w`-bit
    word, `(x mod 2^w) / 2^(w-n)`. -/
def selectorField (c : Config) (x : Nat) : Nat := topField c.selWidth c.n x

/-- A value delayed by exactly `n` clocks from explicit initial contents. -/
def specLatched (n : Nat) (initial : Nat → Bool) (history : Nat → Bool) (t : Nat) : Bool :=
  if n ≤ t then history (t - n) else initial (n - t)

def specData {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t l : Nat) : α :=
  if c.n ≤ t then
    (inputs (t - c.n)).data (rotateIndex (2 ^ c.n) (selectorField c (inputs (t - c.n)).sel) l)
  else
    init.mux (c.n - t)
      (rotateIndex (2 ^ c.n) (selectorField c (init.selDelay (c.n - t)) % 2 ^ t) l)

def specSync {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t : Nat) : Bool :=
  specLatched c.n init.syncDelay (fun k => (inputs k).sync) t

def specDvalid {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t : Nat) : Option Bool :=
  dvalidOf c.async (specLatched c.n init.denDelay (fun k => (inputs k).en) t)

/-- The complete public specification at clock `t`. -/
def spec {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t : Nat) : Output α :=
  { syncOut := specSync c init inputs t
    dvalid := specDvalid c init inputs t
    data := specData c init inputs t }

/-- At any clock at or after the pipeline latency `c.n`, `specData` selects the
    rotated input lane from `c.n` clocks earlier. -/
theorem specData_steady {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t l : Nat) (ht : c.n ≤ t) :
    specData c init inputs t l =
      (inputs (t - c.n)).data (rotateIndex (2 ^ c.n) (selectorField c (inputs (t - c.n)).sel) l) := by
  simp [specData, ht]

end Casper.Blocks.BarrelSwitcher
