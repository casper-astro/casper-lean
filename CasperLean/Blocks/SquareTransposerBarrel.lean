import CasperLean.Blocks.SquareTransposerBarrelArithmetic

/-!
# Registered source-order barrel switcher

Each recursive layer is one clocked mux stage. Selector metadata travels through
the same registers as its payload, representing the delayed slice controls of
the source drawing. The data stages are never gated by `enable`; the enable and
sync sidebands travel for exactly the same number of physical clocks.

This is a represented circuit interpreter, not a theorem about `Netlist.run` or
vendor execution. Its history theorem is derived from individual register and
mux transitions and the independently proved bit-offset arithmetic.
-/

namespace Casper.Blocks.SquareTransposer

structure BarrelPacket (α : Type u) where
  selector : Nat
  sync : Bool
  enable : Bool
  data : Nat → α

def blankPacket (initial : α) : BarrelPacket α :=
  { selector := 0, sync := false, enable := false, data := fun _ => initial }

/-- The source `Mux` switches by one bit's lane offset; its selector is already
    aligned to the payload arriving at this stage. -/
def muxStage (N bit : Nat) (p : BarrelPacket α) : BarrelPacket α :=
  { p with data := fun lane => p.data ((lane + muxOffset bit p.selector) % N) }

/-- Combinational composition in source order: highest selector bit first. -/
def cascade (N : Nat) : Nat → BarrelPacket α → BarrelPacket α
  | 0, p => p
  | bits + 1, p => cascade N bits (muxStage N bits p)

@[simp] theorem muxStage_blank (N bit : Nat) (initial : α) :
    muxStage N bit (blankPacket initial) = blankPacket initial := rfl

@[simp] theorem cascade_selector (N bits : Nat) (p : BarrelPacket α) :
    (cascade N bits p).selector = p.selector := by
  induction bits generalizing p with
  | zero => rfl
  | succ bits ih => exact ih (muxStage N bits p)

@[simp] theorem cascade_sync (N bits : Nat) (p : BarrelPacket α) :
    (cascade N bits p).sync = p.sync := by
  induction bits generalizing p with
  | zero => rfl
  | succ bits ih => exact ih (muxStage N bits p)

@[simp] theorem cascade_enable (N bits : Nat) (p : BarrelPacket α) :
    (cascade N bits p).enable = p.enable := by
  induction bits generalizing p with
  | zero => rfl
  | succ bits ih => exact ih (muxStage N bits p)

@[simp] theorem cascade_blank (N bits : Nat) (initial : α) :
    cascade N bits (blankPacket initial) = blankPacket initial := by
  induction bits with
  | zero => rfl
  | succ bits ih => simpa only [cascade, muxStage_blank] using ih

theorem cascade_data {N : Nat} (_hN : 0 < N) (bits : Nat)
    (p : BarrelPacket α) {lane : Nat} (hlane : lane < N) :
    (cascade N bits p).data lane =
      p.data ((lane + p.selector % (2 ^ bits)) % N) := by
  induction bits generalizing p lane with
  | zero => simp [cascade, Nat.mod_one, Nat.mod_eq_of_lt hlane]
  | succ bits ih =>
    rw [cascade, ih (muxStage N bits p) hlane]
    simp only [muxStage]
    congr 1
    rw [Nat.mod_add_mod]
    have he : lane + p.selector % 2 ^ bits + muxOffset bits p.selector =
        lane + (muxOffset bits p.selector + p.selector % 2 ^ bits) := by omega
    rw [he, muxOffset_split]

theorem cascade_data_full {bits : Nat} (p : BarrelPacket α)
    (hselector : p.selector < 2 ^ bits) {lane : Nat} (hlane : lane < 2 ^ bits) :
    (cascade (2 ^ bits) bits p).data lane =
      p.data ((lane + p.selector) % (2 ^ bits)) := by
  rw [cascade_data (Nat.two_pow_pos bits) bits p hlane,
    Nat.mod_eq_of_lt hselector]

/-- One clock register, then the remaining stages. Because `bits` decreases,
    this is executable for every physical time and finite stage count. -/
def barrelPipeline (N : Nat) (initial : α) :
    Nat → (Nat → BarrelPacket α) → Nat → BarrelPacket α
  | 0, input, time => input time
  | bits + 1, input, time =>
    barrelPipeline N initial bits
      (fun tick => match tick with
        | 0 => blankPacket initial
        | tick + 1 => muxStage N bits (input tick)) time

/-- Unbounded finite-prefix history of the actual registered mux cascade.
    It has no output/refinement hypothesis, and accepts arbitrary controls. -/
theorem barrelPipeline_history (N bits : Nat) (initial : α)
    (input : Nat → BarrelPacket α) (time : Nat) :
    barrelPipeline N initial bits input time =
      if time < bits then blankPacket initial
      else cascade N bits (input (time - bits)) := by
  induction bits generalizing input time with
  | zero => simp [barrelPipeline, cascade]
  | succ bits ih =>
    rw [barrelPipeline, ih]
    by_cases ht : time < bits
    · have ht' : time < bits + 1 := by omega
      simp only [ht, ht', ↓reduceIte]
    · by_cases he : time = bits
      · subst time
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
          cascade_blank, Nat.lt_add_one]
      · have ht' : ¬ time < bits + 1 := by omega
        have hs : time - bits = (time - (bits + 1)) + 1 := by omega
        simp only [ht, ht', ↓reduceIte, hs, cascade]

theorem barrelPipeline_startup (N bits : Nat) (initial : α)
    (input : Nat → BarrelPacket α) {time : Nat} (ht : time < bits) :
    barrelPipeline N initial bits input time = blankPacket initial := by
  rw [barrelPipeline_history]
  simp only [ht, ↓reduceIte]

theorem barrelPipeline_present (N bits : Nat) (initial : α)
    (input : Nat → BarrelPacket α) {time : Nat} (ht : bits ≤ time) :
    barrelPipeline N initial bits input time =
      cascade N bits (input (time - bits)) := by
  rw [barrelPipeline_history]
  simp only [Nat.not_lt.mpr ht, ↓reduceIte]

/-- Every physical input tick reaches the last stage after exactly `bits`
    clocks, without a service or enable hypothesis on the barrel itself. -/
theorem barrelPipeline_delivery (N bits : Nat) (initial : α)
    (input : Nat → BarrelPacket α) (tick : Nat) :
    barrelPipeline N initial bits input (tick + bits) = cascade N bits (input tick) := by
  rw [barrelPipeline_present N bits initial input (by omega)]
  simp only [Nat.add_sub_cancel]

theorem barrelPipeline_selector (N bits : Nat) (initial : α)
    (input : Nat → BarrelPacket α) (time : Nat) :
    (barrelPipeline N initial bits input time).selector =
      if time < bits then 0 else (input (time - bits)).selector := by
  rw [barrelPipeline_history]
  split <;> simp [blankPacket]

theorem barrelPipeline_sync (N bits : Nat) (initial : α)
    (input : Nat → BarrelPacket α) (time : Nat) :
    (barrelPipeline N initial bits input time).sync =
      if time < bits then false else (input (time - bits)).sync := by
  rw [barrelPipeline_history]
  split <;> simp [blankPacket]

theorem barrelPipeline_enable (N bits : Nat) (initial : α)
    (input : Nat → BarrelPacket α) (time : Nat) :
    (barrelPipeline N initial bits input time).enable =
      if time < bits then false else (input (time - bits)).enable := by
  rw [barrelPipeline_history]
  split <;> simp [blankPacket]

theorem barrelPipeline_data {N : Nat} (hN : 0 < N) (bits : Nat) (initial : α)
    (input : Nat → BarrelPacket α) (time : Nat) {lane : Nat} (hlane : lane < N) :
    (barrelPipeline N initial bits input time).data lane =
      if time < bits then initial
      else (input (time - bits)).data
        ((lane + (input (time - bits)).selector % (2 ^ bits)) % N) := by
  rw [barrelPipeline_history]
  split
  · rfl
  · exact cascade_data hN bits (input (time - bits)) hlane

/-- Exact source-width rotation and physical-clock latency in one theorem. -/
theorem barrelPipeline_full {bits : Nat} (initial : α)
    (input : Nat → BarrelPacket α) {time lane : Nat}
    (ht : bits ≤ time) (hlane : lane < 2 ^ bits)
    (hselector : (input (time - bits)).selector < 2 ^ bits) :
    (barrelPipeline (2 ^ bits) initial bits input time).data lane =
      (input (time - bits)).data
        ((lane + (input (time - bits)).selector) % (2 ^ bits)) := by
  rw [barrelPipeline_present (2 ^ bits) bits initial input ht]
  exact cascade_data_full _ hselector hlane

end Casper.Blocks.SquareTransposer
