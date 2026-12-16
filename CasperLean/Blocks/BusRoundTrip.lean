/-
  Round trips through the actual bus_create and bus_expand generators.
  Components are composed as streams under reference Netlist.eval. This does not
  assert execution of a flattened drawing or a Prim.lib hierarchy by Netlist.run.
-/
import CasperLean.Blocks.BusComposition
import CasperLean.Blocks.BusExpandProofs

namespace Casper.Blocks
open Casper.HW

private theorem lane_widths (lanes : List BusExpandLane) (v : ℕ → TV)
    (hty : ∀ q (hq : q < lanes.length), (v q).ty = (lanes[q]'hq).ty) :
    ((List.range lanes.length).map fun q => (v q).ty.w) = busExpandWidths lanes := by
  apply List.ext_getElem
  · simp [busExpandWidths]
  · intro i hleft hright
    have hi : i < lanes.length := by simpa [busExpandWidths] using hright
    simp [busExpandWidths, hty i hi, BusExpandLane.ty]

/-- Packing and then splitting recovers every original typed arithmetic lane.
Widths may differ, and each lane has its own signedness and integer binary point.
Every raw input must fit its declared width; the generated split types must match
the original types. The two component evaluations each have fuel at least four. -/
theorem busCreate_busExpand_roundTrip (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) (inp : ℕ → ℕ → Option TV) (v : ℕ → TV)
    (t f : ℕ) (hf : 4 ≤ f)
    (hty : ∀ q (hq : q < lanes.length), (v q).ty = (lanes[q]'hq).ty)
    (hv : ∀ q < lanes.length, inp (q + 1) t = some (v q))
    (hfit : ∀ q < lanes.length, (v q).bits < 2 ^ (v q).ty.w) :
    ∃ pack split,
      busCreate (lanes.length : ℤ) = .ok pack ∧
      busExpand (busExpandParams lanes) = .ok split ∧
      ∀ q < lanes.length,
        split.eval (fun _ s => pack.eval inp f s .busOut 1) f t (.out (lanes.length - q)) 1 =
          inp (q + 1) t := by
  obtain ⟨pack, hpack, hout⟩ := busCreate_correct lanes.length hn inp v t f hv hf
  have hw := lane_widths lanes v hty
  let packed := fun (_ : ℕ) s => pack.eval inp f s .busOut 1
  let words := (List.range lanes.length).map fun q => ((v q).bits, (v q).ty.w)
  have hp : packed 1 t = some ⟨{ w := (busExpandWidths lanes).sum }, concat words⟩ := by
    simpa only [packed, words, hw] using hout
  obtain ⟨split, hsplit, houts⟩ := busExpand_correct lanes hn hval packed
    { w := (busExpandWidths lanes).sum } (concat words) t f rfl hp hf
  refine ⟨pack, split, hpack, hsplit, ?_⟩
  intro q hq
  change split.eval packed f t (.out (lanes.length - q)) 1 = _
  rw [(houts q hq).2, hv q hq]
  have hfits : Fits words := by
    rintro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact hfit j (List.mem_range.mp hj)
  have hfield := field_concat words hfits q (by simpa [words] using hq)
  have hw' : words.map Prod.snd = busExpandWidths lanes := by
    simpa [words, List.map_map, Function.comp_def] using hw
  rw [hw'] at hfield
  have hfield' : field (busExpandWidths lanes) (concat words) q = (v q).bits := by
    simpa [words] using hfield
  rw [hfield', ← hty q hq]

/-- Splitting a word and repacking all lanes retains its low declared-width bits.
Repacking produces the canonical unsigned bus type, regardless of the input's
signedness or binary point. This statement also describes oversized raw words. -/
theorem busExpand_busCreate_repack (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x t f : ℕ)
    (hw : ty.w = (busExpandWidths lanes).sum) (hx : inp 1 t = some ⟨ty, x⟩) (hf : 4 ≤ f) :
    ∃ split pack,
      busExpand (busExpandParams lanes) = .ok split ∧
      busCreate (lanes.length : ℤ) = .ok pack ∧
      pack.eval (fun port s => split.eval inp f s (.out (lanes.length - (port - 1))) 1)
        f t .busOut 1 =
          some ⟨{ w := (busExpandWidths lanes).sum }, x % 2 ^ (busExpandWidths lanes).sum⟩ := by
  obtain ⟨split, hsplit, houts⟩ := busExpand_correct lanes hn hval inp ty x t f hw hx hf
  let splitInputs := fun port s => split.eval inp f s (.out (lanes.length - (port - 1))) 1
  let v := fun q => (⟨(lanes.getD q ⟨0, 0, false⟩).ty,
    field (busExpandWidths lanes) x q⟩ : TV)
  have hty : ∀ q (hq : q < lanes.length), (v q).ty = (lanes[q]'hq).ty := by
    intro q hq
    simp [v, List.getElem?_eq_getElem hq]
  have hv : ∀ q < lanes.length, splitInputs (q + 1) t = some (v q) := by
    intro q hq
    simp only [splitInputs, Nat.add_sub_cancel]
    rw [(houts q hq).2]
    simp [v, List.getElem?_eq_getElem hq]
  obtain ⟨pack, hpack, hout⟩ := busCreate_correct lanes.length hn splitInputs v t f hv hf
  have hwidths := lane_widths lanes v hty
  have hwords : ((List.range lanes.length).map fun q => ((v q).bits, (v q).ty.w)) =
      busFields (busExpandWidths lanes) x := by
    apply List.ext_getElem
    · simp [busFields, busExpandWidths]
    · intro i hleft hright
      have hi : i < lanes.length := by simpa using hleft
      simp [v, busFields, busExpandWidths, List.getElem?_eq_getElem hi, BusExpandLane.ty]
  refine ⟨split, pack, hsplit, hpack, ?_⟩
  change pack.eval splitInputs f t .busOut 1 = _
  rw [hout, hwidths, hwords, concat_busFields]

/-- For a word fitting its total width, splitting and repacking restores the raw
word exactly, in the canonical unsigned bus type. -/
theorem busExpand_busCreate_roundTrip (lanes : List BusExpandLane) (hn : 0 < lanes.length)
    (hval : ∀ a ∈ lanes, a.Valid) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x t f : ℕ)
    (hw : ty.w = (busExpandWidths lanes).sum) (hx : inp 1 t = some ⟨ty, x⟩) (hf : 4 ≤ f)
    (hfit : x < 2 ^ (busExpandWidths lanes).sum) :
    ∃ split pack,
      busExpand (busExpandParams lanes) = .ok split ∧
      busCreate (lanes.length : ℤ) = .ok pack ∧
      pack.eval (fun port s => split.eval inp f s (.out (lanes.length - (port - 1))) 1)
        f t .busOut 1 = some ⟨{ w := (busExpandWidths lanes).sum }, x⟩ := by
  simpa only [Nat.mod_eq_of_lt hfit] using
    busExpand_busCreate_repack lanes hn hval inp ty x t f hw hx hf

end Casper.Blocks
