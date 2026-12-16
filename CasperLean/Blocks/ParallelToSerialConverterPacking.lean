import CasperLean.Blocks.ParallelToSerialConverterStructure

/-!
# Exact packing and bit coverage

The source selects contiguous `w`-bit slices and serializes them in the selected
chunk order. Reassembling the observed slices therefore recovers every input bit,
not merely the identity of a list of equal-valued observations. All arithmetic
below is exact natural-number radix arithmetic checked by Lean.
-/

namespace Casper.ParallelToSerial

/-- Positional reconstruction from a low-to-high sequence of radix digits. -/
def packDigits (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, digit => digit 0 + base * packDigits base n (fun i => digit (i + 1))

theorem packDigits_congr (base n : Nat) (a b : Nat → Nat)
    (h : ∀ i, i < n → a i = b i) : packDigits base n a = packDigits base n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [packDigits, h 0 (by omega)]
    rw [ih (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i hi => h (i + 1) (by omega))]

/-- All digits of a fitted natural word reconstruct that word exactly. -/
theorem pack_radix (base n x : Nat) (hb : 0 < base) (hx : x < base ^ n) :
    packDigits base n (fun i => x / base ^ i % base) = x := by
  induction n generalizing x with
  | zero =>
    have hzero : x = 0 := by simpa using Nat.lt_one_iff.mp (by simpa using hx)
    subst x
    rfl
  | succ n ih =>
    have hquot : x / base < base ^ n :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.pow_succ] using hx)
    have hdigits : (fun i => x / base ^ (i + 1) % base) =
        (fun i => (x / base) / base ^ i % base) := by
      funext i
      simp [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    simp only [packDigits, Nat.pow_zero, Nat.div_one]
    rw [hdigits, ih (x / base) hquot]
    exact Nat.mod_add_div x base

/-- Repack the source slices in their original LSB-indexed positions. -/
def repack {n w : Nat} (pin : BitVec (n * w)) : Nat :=
  packDigits (2 ^ w) n (fun lane => (slice pin lane).toNat)

/-- Every bit of the parallel input is recovered, for arbitrary sizes and data.
Zero-width and zero-stage extensions also have the unique zero-length word. -/
theorem repack_slices {n w : Nat} (pin : BitVec (n * w)) :
    repack pin = pin.toNat := by
  have hfit : pin.toNat < (2 ^ w) ^ n := by
    simpa [Nat.pow_mul'] using pin.isLt
  have h := pack_radix (2 ^ w) n pin.toNat (Nat.two_pow_pos w) hfit
  simpa [repack, slice, BitVec.toNat_ofNat, Nat.pow_mul'] using h

/-- Reassemble a serial sequence in its declared physical width. -/
def reassemble (o : ChunkOrder) (n w : Nat) (serial : Nat → BitVec w) : BitVec (n * w) :=
  BitVec.ofNat (n * w)
    (packDigits (2 ^ w) n (fun lane => (serial (serialLane o n lane)).toNat))

/-- Ordered slice delivery suffices for exact whole-word reconstruction. -/
theorem reassemble_slices (o : ChunkOrder) {n w : Nat} (pin : BitVec (n * w))
    (serial : Nat → BitVec w)
    (h : ∀ j, j < n → serial j = slice pin (serialLane o n j)) :
    reassemble o n w serial = pin := by
  have hdigits : packDigits (2 ^ w) n (fun lane => (serial (serialLane o n lane)).toNat) =
      repack pin := by
    apply packDigits_congr
    intro i hi
    rw [h _ (serialLane_lt o hi), serialLane_inverse o hi]
  simp [reassemble, hdigits, repack_slices]

/-- Every physical input-bit position lies in exactly the appropriate finite
lane and within-lane offset; positive width is the sole arithmetic premise. -/
theorem bit_partition {n w : Nat} (hw : 0 < w) (bit : Nat) (hbit : bit < n * w) :
    bit / w < n ∧ bit % w < w ∧ (bit / w) * w + bit % w = bit := by
  refine ⟨(Nat.div_lt_iff_lt_mul hw).mpr hbit, Nat.mod_lt bit hw, ?_⟩
  simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div bit w

/-- The parent does not assert that the inherited pin width equals its nominal
parameter. Every represented slice ignores bits above the nominal `n*w` range.
This bit-vector identity also holds for zero extension; physical narrow-pin
legality remains a separate vendor boundary. -/
theorem slice_truncate {p n w : Nat} (raw : BitVec p) (lane : Nat) (hl : lane < n) :
    BitVec.ofNat w (raw.toNat / 2 ^ (lane * w)) =
      slice (raw.setWidth (n * w)) lane := by
  have hbound : lane * w + w ≤ n * w := by
    have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hl)
    simpa [Nat.succ_mul] using h
  have h := BitVec.extractLsb'_setWidth_of_le
    (b := raw) (start := lane * w) (len := w) (w' := n * w) hbound
  simpa [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, slice] using h.symm

/-- Removing event instrumentation at the public port recovers physical output. -/
theorem trackedOutput_erases (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) :
    (trackedOutput o inputs t).map Tracked.bits = output o inputs t := by
  by_cases hn : 0 < n <;>
    simp [trackedOutput, output, hn, trackedRun_erases]

/-- Physical output delivery follows from the event-identity contract and its
proved erasure bridge. The premises refer only to input-side service. -/
theorem service_word_delivery (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) (j : Nat) (hj : j < n) :
    output o inputs (clock + 1 + service.elapsed j) =
      some (slice (inputs clock).pin (serialLane o n j)) := by
  rw [← trackedOutput_erases, service_delivery o service j hj]
  rfl

/-- Every input bit is delivered under the input-side schedule. Reassembling
the physical output words recovers the entire loaded word exactly. `getD` is
total notation; service_word_delivery proves every sampled output is present. -/
theorem service_reconstruction (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) :
    reassemble o n w (fun j =>
      (output o inputs (clock + 1 + service.elapsed j)).getD 0) = (inputs clock).pin := by
  apply reassemble_slices o
  intro j hj
  simp [service_word_delivery o service j hj]

/-- Whole-word reconstruction for the generated graph's actual public runner,
using the proved graph/chain bridge rather than silently changing interpreters. -/
theorem generated_service_reconstruction (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w}
    {clock : Nat} (service : ServiceSchedule inputs clock) :
    reassemble o n w (fun j =>
      (graphOutput (generatedGraph o n w) inputs
        (clock + 1 + service.elapsed j)).getD 0) = (inputs clock).pin := by
  simpa only [generated_output_run] using service_reconstruction o service

/-- Actual output, in terms of the original word and shift ordinal. -/
theorem generated_delivery (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w}
    {clock : Nat} (service : ServiceSchedule inputs clock) (j : Nat) (hj : j < n) :
    graphOutput (generatedGraph o n w) inputs (clock + 1 + service.elapsed j) =
      some (slice (inputs clock).pin (if o = .lsb then j else n - 1 - j)) := by
  rw [generated_output_run, service_word_delivery o service j hj]
  cases o <;> rfl

theorem lsb_first_delivery {n w : Nat} {inputs : Nat → Input n w}
    {clock : Nat} (service : ServiceSchedule inputs clock) (j : Nat) (hj : j < n) :
    graphOutput (generatedGraph .lsb n w) inputs (clock + 1 + service.elapsed j) =
      some (slice (inputs clock).pin j) :=
  generated_delivery .lsb service j hj

end Casper.ParallelToSerial
