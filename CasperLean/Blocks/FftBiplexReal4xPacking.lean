import CasperLean.Blocks.RiToCComplete
import CasperLean.Blocks.BusCreateComplete
import CasperLean.Blocks.BusExpandEqualRunProofs
import CasperLean.Blocks.BusExpandCompleteFields

/-!
The parent's zero-latency real/imaginary packing and final MSB-relative
division wiring. Executable packing uses the accepted combinational child
formulas, and its public relation independently recovers each real/imaginary
field and each group. Final extraction executes the actual Slice primitive
and reinterpret; its independent field relation covers every input width,
including floating/fixed width mismatches and absent/short words.
-/
namespace Casper.Blocks.FftBiplexReal4x.Packing
open Casper.HW

def component (width bits : Nat) : TV :=
  ⟨{ w := width }, bits % 2 ^ width⟩

def realPort (group : Nat) (odd : Bool) : Nat :=
  4 * group + if odd then 2 else 0

def imaginaryPort (group : Nat) (odd : Bool) : Nat := realPort group odd + 1

def pairWord (width : Nat) (input : Nat → Nat) (odd : Bool) (group : Nat) : TV :=
  ⟨{ w := width + width },
   (component width (input (realPort group odd))).bits * 2 ^ width +
     (component width (input (imaginaryPort group odd))).bits⟩

def pairWords (count width : Nat) (input : Nat → Nat) (odd : Bool) : List TV :=
  (List.range count).map (pairWord width input odd)

def packedBus (count width : Nat) (input : Nat → Nat) (odd : Bool) : TV :=
  ⟨{ w := ((pairWords count width input odd).map (·.ty.w)).sum },
    Casper.concat ((pairWords count width input odd).map fun value => (value.bits, value.ty.w))⟩

theorem component_admissible (width bits : Nat) (positive : 0 < width) :
    RiToCInput (component width bits) :=
  ⟨positive, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem pair_word_contract (width : Nat) (input : Nat → Nat) (odd : Bool)
    (group : Nat) (positive : 0 < width) :
    RiToCWord (component width (input (realPort group odd)))
      (component width (input (imaginaryPort group odd))) (pairWord width input odd group) :=
  riToC_word_pack _ _ (component_admissible _ _ positive) (component_admissible _ _ positive)

theorem pairs_admissible (count width : Nat) (input : Nat → Nat) (odd : Bool)
    (positive : 0 < width) : BusCreateInputs (pairWords count width input odd) := by
  intro value present
  obtain ⟨group, _, rfl⟩ := List.mem_map.mp present
  have pair := pair_word_contract width input odd group positive
  exact ⟨by change 0 < width + width; omega, pair.2.1⟩

/-- A tuple of independent quotient/remainder pair contracts and the accepted
MSB-first bus field contract. It does not call packedBus or pairWord. -/
def InputPackingContract (count width : Nat) (input : Nat → Nat) (odd : Bool)
    (output : TV) : Prop :=
  ∃ paired : Nat → TV,
    (∀ group, group < count →
      RiToCWord (component width (input (if odd then 4 * group + 2 else 4 * group)))
        (component width (input (if odd then 4 * group + 3 else 4 * group + 1))) (paired group)) ∧
    BusCreateWord ((List.range count).map paired) output

theorem input_packing_contract (count width : Nat) (input : Nat → Nat) (odd : Bool)
    (positive : 0 < width) :
    InputPackingContract count width input odd (packedBus count width input odd) := by
  refine ⟨pairWord width input odd, ?_,
    busCreate_word_pack _ (pairs_admissible count width input odd positive)⟩
  intro group _
  cases odd with
  | false => exact pair_word_contract width input false group positive
  | true => exact pair_word_contract width input true group positive

theorem packed_width (count width : Nat) (input : Nat → Nat) (odd : Bool) :
    (packedBus count width input odd).ty.w = count * (2 * width) := by
  simp [packedBus, pairWords, pairWord, List.map_map, Function.comp_def, two_mul]

theorem packed_metadata (count width : Nat) (input : Nat → Nat) (odd : Bool) :
    (packedBus count width input odd).ty = { w := count * (2 * width) } := by
  have widthEq := packed_width count width input odd
  exact congrArg (fun w => ({ w := w } : Ty)) widthEq

theorem packed_field (count width : Nat) (input : Nat → Nat) (odd : Bool)
    (positive : 0 < width) (group : Nat) (present : group < count) :
    Casper.field (List.replicate count (2 * width))
      (packedBus count width input odd).bits group = (pairWord width input odd group).bits := by
  have packed := busCreate_word_pack (pairWords count width input odd)
    (pairs_admissible count width input odd positive)
  have field := packed.2.2.1 group (by simpa [pairWords] using present)
  simpa [pairWords, pairWord, List.map_map, Function.comp_def, two_mul, present,
    packedBus] using field

def pairHistories (width : Nat) (input : Nat → Nat → Nat) (odd : Bool)
    (group horizon : Nat) : Array (Array (Option TV)) :=
  #[(List.range (horizon + 1)).toArray.map
      (fun t => some (component width (input t (realPort group odd)))),
    (List.range (horizon + 1)).toArray.map
      (fun t => some (component width (input t (imaginaryPort group odd))))]

/-- Zero-based history slots 0 and 1 supply the real and imaginary pins. -/
theorem numbered_pair_histories (width : Nat) (input : Nat → Nat → Nat)
    (g horizon t : Nat) (within : t ≤ horizon) :
    let pin := fun (odd : Bool) (i : Nat) =>
      (((pairHistories width input odd g horizon)[i]?.bind (·[t]?)).getD none)
    pin false 0 = some (component width (input t (4 * g))) ∧
    pin false 1 = some (component width (input t (4 * g + 1))) ∧
    pin true 0 = some (component width (input t (4 * g + 2))) ∧
    pin true 1 = some (component width (input t (4 * g + 3))) := by
  dsimp only
  simp [pairHistories, imaginaryPort, realPort, show t < horizon + 1 by omega, Nat.add_assoc]

theorem pair_runner_bridge (width : Nat) (input : Nat → Nat → Nat) (odd : Bool)
    (group horizon time : Nat) (within : time ≤ horizon) :
    (((riToC.run (pairHistories width input odd group horizon) horizon)[0]?.bind
      (·[time]?)).getD none) = some (pairWord width (input time) odd group) := by
  apply riToC_run_value horizon time _
    (component width (input time (realPort group odd)))
    (component width (input time (imaginaryPort group odd))) within
  · simp [pairHistories, show time < horizon + 1 by omega]
  · simp [pairHistories, show time < horizon + 1 by omega]

def busHistories (count width : Nat) (input : Nat → Nat → Nat) (odd : Bool)
    (horizon : Nat) : Array (Array (Option TV)) :=
  (List.range count).toArray.map fun group =>
    (List.range (horizon + 1)).toArray.map fun t => some (pairWord width (input t) odd group)

theorem bus_runner_bridge (count width : Nat) (input : Nat → Nat → Nat)
    (odd : Bool) (nonempty : 0 < count) (fuel horizon time : Nat) (within : time ≤ horizon) :
    (((Netlist.sem fuel (busCreate (count : Int))
      (busHistories count width input odd horizon) horizon)[0]?.bind (·[time]?)).getD none) =
      some (packedBus count width (input time) odd) := by
  have value := busCreate_sem_value count nonempty fuel horizon time
    (busHistories count width input odd horizon) (pairWord width (input time) odd) within
    (by intro group present; simp [busHistories, present, show time < horizon + 1 by omega])
  simpa [packedBus, pairWords, List.map_map, Function.comp_def] using value

/-- outputWidth in the source is twice the component width. The signed Slice
offset is measured from the actual upstream MSB, including mismatched widths. -/
def extract (outWidth group : Nat) (input : Option TV) : Option TV := do
  let word ← input
  let sliced ← (Prim.sliceU (2 * outWidth)
    (-((group * (2 * outWidth) : Nat) : Int)) false).evalComb [word]
  (Prim.reinterpret .unsigned 0).evalComb [sliced]

def fieldSpecification (outWidth group : Nat) (input : Option TV) : Option TV := do
  let word ← input
  if group * (2 * outWidth) + 2 * outWidth ≤ word.ty.w then
    some ⟨{ w := 2 * outWidth },
      word.bits / 2 ^ (word.ty.w - group * (2 * outWidth) - 2 * outWidth) % 2 ^ (2 * outWidth)⟩
  else none

theorem extract_specification (outWidth group : Nat) (input : Option TV) :
    extract outWidth group input = fieldSpecification outWidth group input := by
  cases input with
  | none => rfl
  | some word =>
      have offset : -((group * (2 * outWidth) : Nat) : Int) ≤ 0 := by omega
      by_cases fits : group * (2 * outWidth) + 2 * outWidth ≤ word.ty.w
      · have nonnegative : 0 ≤ (word.ty.w : Int) +
            -((group * (2 * outWidth) : Nat) : Int) - ((2 * outWidth : Nat) : Int) := by omega
        have natural : ((word.ty.w : Int) +
            -((group * (2 * outWidth) : Nat) : Int) - ((2 * outWidth : Nat) : Int)).toNat =
            word.ty.w - group * (2 * outWidth) - 2 * outWidth := by omega
        simp only [extract, fieldSpecification, Prim.evalComb, Prim.sliceTy,
          fits, offset, nonnegative, natural, Bool.false_eq_true, not_false_eq_true,
          true_or, and_true, true_and, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      · have negative : ¬0 ≤ (word.ty.w : Int) +
            -((group * (2 * outWidth) : Nat) : Int) - ((2 * outWidth : Nat) : Int) := by omega
        simp only [extract, fieldSpecification, Prim.evalComb, fits, offset, negative,
          false_and, true_and, ↓reduceIte,
          Option.bind_eq_bind, Option.bind_some, Option.bind_none]

def outputLane (outWidth : Nat) : BusExpandMixedLane := ⟨2 * outWidth, 0, .unsigned⟩

theorem extract_field_sample (outWidth group : Nat) (input : Option TV) :
    extract outWidth group input =
      busExpandFieldSample (outputLane outWidth) (group * (2 * outWidth)) input := by
  rw [extract_specification]
  rfl

theorem extract_missing (outWidth group : Nat) : extract outWidth group none = none := rfl

theorem extract_short (outWidth group : Nat) (word : TV)
    (short : word.ty.w < group * (2 * outWidth) + 2 * outWidth) :
    extract outWidth group (some word) = none := by
  rw [extract_specification]
  simp [fieldSpecification, show ¬group * (2 * outWidth) + 2 * outWidth ≤ word.ty.w by omega]

theorem extract_present (outWidth group : Nat) (word : TV)
    (fits : group * (2 * outWidth) + 2 * outWidth ≤ word.ty.w) :
    ∃ output, extract outWidth group (some word) = some output ∧
      BusExpandFieldWord (outputLane outWidth) (group * (2 * outWidth)) word output := by
  rw [extract_field_sample]
  exact busExpand_field_present (outputLane outWidth) _ word rfl fits

theorem extract_coverage (outWidth group : Nat) (word : TV) :
    (extract outWidth group (some word)).isSome =
      decide (group * (2 * outWidth) + 2 * outWidth ≤ word.ty.w) := by
  rw [extract_specification]
  simp only [fieldSpecification, Option.bind_eq_bind, Option.bind_some]
  split <;> simp_all

theorem extract_word_metadata (outWidth group : Nat) (input : Option TV) (output : TV)
    (present : extract outWidth group input = some output) :
    output.ty = { w := 2 * outWidth } ∧ output.bits < 2 ^ (2 * outWidth) := by
  rw [extract_specification] at present
  cases input with
  | none => cases present
  | some word =>
      simp only [fieldSpecification, Option.bind_eq_bind, Option.bind_some] at present
      split at present
      · cases present
        exact ⟨rfl, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      · cases present

theorem equal_lane_cycle (count outWidth group : Nat) (within : group < count)
    (input : Option TV) :
    busExpandLaneCycle (List.replicate count ⟨2 * outWidth, 0, false⟩) group input =
      extract outWidth group input := by
  have offset : busExpandOffset (List.replicate count ⟨2 * outWidth, 0, false⟩) group =
      group * (2 * outWidth) := by
    simp [busExpandOffset, busExpandWidths, List.take_replicate,
      Nat.min_eq_left (Nat.le_of_lt within)]
  simp only [busExpandLaneCycle, extract, offset]
  have lane : (List.replicate count (⟨2 * outWidth, 0, false⟩ : BusExpandLane)).getD group
      ⟨0, 0, false⟩ = ⟨2 * outWidth, 0, false⟩ := by simp [within]
  simp only [lane, Bool.false_eq_true, ↓reduceIte]

/-- Actual accepted equal-size bus_expand generator, with no restriction that
the upstream width equal the requested total output width. Missing inputs,
short histories, and overrunning later slices are included. -/
theorem equal_runner_bridge (count outWidth : Nat)
    (nonempty : 0 < count) (positive : 0 < outWidth)
    (fuel horizon time group : Nat) (within : time ≤ horizon) (lane : group < count)
    (inputs : Array (Array (Option TV))) :
    (((Netlist.sem fuel
      (busExpand ⟨true, count, [2 * outWidth], [0], [0]⟩) inputs horizon)[group]?.bind
      (·[time]?)).getD none) =
      extract outWidth group ((inputs[0]?.bind (·[time]?)).getD none) := by
  have generated : Netlist.sem fuel
      (busExpand ⟨true, count, [2 * outWidth], [0], [0]⟩) inputs horizon =
      busExpandLaneStreams (List.replicate count ⟨2 * outWidth, 0, false⟩) inputs horizon := by
    simpa using busExpandEqual_sem count (2 * outWidth) 0 false nonempty
      (by omega) (by omega) fuel horizon inputs
  rw [generated]
  simp only [busExpandLaneStreams, List.length_replicate, Array.getElem?_map,
    List.getElem?_toArray, List.getElem?_range, lane,
    show time < horizon + 1 by omega, Option.map_some, Option.bind_some, Option.getD_some]
  exact equal_lane_cycle count outWidth group lane _

def componentPort (group : Nat) (odd imaginary : Bool) : Nat :=
  realPort group odd + if imaginary then 1 else 0

def inputEvent (time group : Nat) (odd imaginary : Bool) : Nat × Nat :=
  (time, componentPort group odd imaginary)

theorem component_port_injective (left right : Nat) (oddLeft oddRight imagLeft imagRight : Bool)
    (same : componentPort left oddLeft imagLeft = componentPort right oddRight imagRight) :
    left = right ∧ oddLeft = oddRight ∧ imagLeft = imagRight := by
  cases oddLeft <;> cases oddRight <;> cases imagLeft <;> cases imagRight <;>
    simp [componentPort, realPort] at * <;> omega

theorem input_event_injective (t u left right : Nat) (oddLeft oddRight imagLeft imagRight : Bool)
    (same : inputEvent t left oddLeft imagLeft = inputEvent u right oddRight imagRight) :
    t = u ∧ left = right ∧ oddLeft = oddRight ∧ imagLeft = imagRight := by
  have clock := congrArg Prod.fst same
  have port := congrArg Prod.snd same
  exact ⟨clock, component_port_injective left right oddLeft oddRight imagLeft imagRight port⟩

theorem component_port_in_range (count group : Nat) (odd imaginary : Bool)
    (within : group < count) : componentPort group odd imaginary < 4 * count := by
  cases odd <;> cases imaginary <;> simp [componentPort, realPort] <;> omega

theorem output_group_stream_injective (g h : Nat) (k j : Fin 4)
    (same : 4 * g + k.val = 4 * h + j.val) : g = h ∧ k = j := by
  have hk := k.isLt
  have hj := j.isLt
  have groups : g = h := by omega
  refine ⟨groups, Fin.ext ?_⟩
  omega

/-- Full-width slicing preserves the low bit and never assigns it to the next lane. -/
theorem floating_lane_separation :
    extract 32 0 (some ⟨{ w := 128 }, 2 ^ 64⟩) = some ⟨{ w := 64 }, 1⟩ ∧
    extract 32 1 (some ⟨{ w := 128 }, 2 ^ 64⟩) = some ⟨{ w := 64 }, 0⟩ := by decide

theorem later_slice_missing_witness :
    extract 18 1 (some ⟨{ w := 64 }, 0⟩) = none := by decide

end Casper.Blocks.FftBiplexReal4x.Packing
