/- Encoded lane and packed-output values for complex bus_mult. -/
import CasperLean.Blocks.BusMultComplexChild
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Blocks.CmultTimedArithmetic

namespace Casper.Blocks
open Casper.HW Casper.Fixed

def busMultComplexWidthsA (lanes : List BusMultComplexLane) : List ℕ :=
  busExpandWidths (busMultComplexInputsA lanes)
def busMultComplexWidthsB (lanes : List BusMultComplexLane) : List ℕ :=
  busExpandWidths (busMultComplexInputsB lanes)
def busMultComplexOutputWidths (lanes : List BusMultComplexLane) : List ℕ :=
  lanes.map fun l => 2*l.outputWidth

def busMultComplexPairA (lanes : List BusMultComplexLane) (x i : ℕ) : ℕ :=
  Casper.field (busMultComplexWidthsA lanes) x i
def busMultComplexPairB (lanes : List BusMultComplexLane) (x i : ℕ) : ℕ :=
  Casper.field (busMultComplexWidthsB lanes) x i

def busMultComplexAR (lanes : List BusMultComplexLane) (x i : ℕ) : ℕ :=
  busMultComplexPairA lanes x i / 2^(busMultComplexAt lanes i).a.width
def busMultComplexAI (lanes : List BusMultComplexLane) (x i : ℕ) : ℕ :=
  busMultComplexPairA lanes x i % 2^(busMultComplexAt lanes i).a.width
def busMultComplexBR (lanes : List BusMultComplexLane) (x i : ℕ) : ℕ :=
  busMultComplexPairB lanes x i / 2^(busMultComplexAt lanes i).b.width
def busMultComplexBI (lanes : List BusMultComplexLane) (x i : ℕ) : ℕ :=
  busMultComplexPairB lanes x i % 2^(busMultComplexAt lanes i).b.width

/-- Splitter output for each complex pair is exactly the corresponding cmult input. -/
theorem busMultComplexPairA_packed (lanes : List BusMultComplexLane) (x i : ℕ) :
    busMultComplexPairA lanes x i = Casper.ComplexBits.packed (busMultComplexAt lanes i).a.width
      (busMultComplexAR lanes x i) (busMultComplexAI lanes x i) := by
  simp [busMultComplexAR,busMultComplexAI,Casper.ComplexBits.packed,Nat.div_add_mod']

theorem busMultComplexPairB_packed (lanes : List BusMultComplexLane) (x i : ℕ) :
    busMultComplexPairB lanes x i = Casper.ComplexBits.packed (busMultComplexAt lanes i).b.width
      (busMultComplexBR lanes x i) (busMultComplexBI lanes x i) := by
  simp [busMultComplexBR,busMultComplexBI,Casper.ComplexBits.packed,Nat.div_add_mod']

private theorem bmc_widthA (lanes : List BusMultComplexLane) (i : ℕ) (hi : i < lanes.length) :
    (busMultComplexWidthsA lanes).getD i 0 = 2*(busMultComplexAt lanes i).a.width := by
  simp [busMultComplexWidthsA,busExpandWidths,busMultComplexInputsA,busMultComplexAt,
    List.map_map,Function.comp_def,List.getElem?_eq_getElem hi]
private theorem bmc_widthB (lanes : List BusMultComplexLane) (i : ℕ) (hi : i < lanes.length) :
    (busMultComplexWidthsB lanes).getD i 0 = 2*(busMultComplexAt lanes i).b.width := by
  simp [busMultComplexWidthsB,busExpandWidths,busMultComplexInputsB,busMultComplexAt,
    List.map_map,Function.comp_def,List.getElem?_eq_getElem hi]

/-- The field slicer guarantees both recovered components fit, even if the input raw word does not. -/
theorem busMultComplexA_fit (lanes : List BusMultComplexLane) (x i : ℕ) (hi : i < lanes.length) :
    busMultComplexAR lanes x i < 2^(busMultComplexAt lanes i).a.width ∧
    busMultComplexAI lanes x i < 2^(busMultComplexAt lanes i).a.width := by
  have h := Casper.field_lt (busMultComplexWidthsA lanes) x i
  rw [bmc_widthA lanes i hi] at h
  constructor
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    simpa [busMultComplexAR,busMultComplexPairA,← pow_add,show (busMultComplexAt lanes i).a.width +
      (busMultComplexAt lanes i).a.width = 2*(busMultComplexAt lanes i).a.width by omega] using h
  · exact Nat.mod_lt _ (by positivity)

theorem busMultComplexB_fit (lanes : List BusMultComplexLane) (x i : ℕ) (hi : i < lanes.length) :
    busMultComplexBR lanes x i < 2^(busMultComplexAt lanes i).b.width ∧
    busMultComplexBI lanes x i < 2^(busMultComplexAt lanes i).b.width := by
  have h := Casper.field_lt (busMultComplexWidthsB lanes) x i
  rw [bmc_widthB lanes i hi] at h
  constructor
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    simpa [busMultComplexBR,busMultComplexPairB,← pow_add,show (busMultComplexAt lanes i).b.width +
      (busMultComplexAt lanes i).b.width = 2*(busMultComplexAt lanes i).b.width by omega] using h
  · exact Nat.mod_lt _ (by positivity)

/-- Actual nested cmult result for one lane, with the three active source latencies accumulated. -/
def busMultComplexLaneValue (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t i : ℕ) : TV :=
  let l := busMultComplexAt lanes i
  cmOutput l.cmultCfg
    (delayed L.total 0 (fun s => busMultComplexAR lanes (x s) i) t)
    (delayed L.total 0 (fun s => busMultComplexAI lanes (x s) i) t)
    (delayed L.total 0 (fun s => busMultComplexBR lanes (y s) i) t)
    (delayed L.total 0 (fun s => busMultComplexBI lanes (y s) i) t)

/-- Output of the actual outer bus-create, in source lane order. -/
def busMultComplexOutput (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t : ℕ) : TV :=
  let vs := (List.range lanes.length).map (fun i => busMultComplexLaneValue lanes L x y t i)
  ⟨{w := (vs.map (·.ty.w)).sum}, Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

/-- Each nested complex result fits its full paired width. -/
theorem busMultComplexLaneValue_fitted (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t i : ℕ) :
    (busMultComplexLaneValue lanes L x y t i).bits < 2^(busMultComplexLaneValue lanes L x y t i).ty.w := by
  let l := busMultComplexAt lanes i
  let ar := delayed L.total 0 (fun s => busMultComplexAR lanes (x s) i) t
  let ai := delayed L.total 0 (fun s => busMultComplexAI lanes (x s) i) t
  let br := delayed L.total 0 (fun s => busMultComplexBR lanes (y s) i) t
  let bi := delayed L.total 0 (fun s => busMultComplexBI lanes (y s) i) t
  have hr : cmWord l.cmultCfg (cmReal l.cmultCfg ar ai br bi) < 2^l.outputWidth := toBits_lt _ _
  have hi : cmWord l.cmultCfg (cmImag l.cmultCfg ar ai br bi) < 2^l.outputWidth := toBits_lt _ _
  have h := Casper.ComplexBits.packed_lt l.outputWidth _ _ hr hi
  simpa [busMultComplexLaneValue,cmOutput,Casper.ComplexBits.packed,
    BusMultComplexLane.cmultCfg,l,ar,ai,br,bi,show 2*l.outputWidth=l.outputWidth+l.outputWidth by omega] using h

private theorem bmcOutputWidths (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t : ℕ) :
    ((List.range lanes.length).map (fun i => (busMultComplexLaneValue lanes L x y t i).ty.w)) =
      busMultComplexOutputWidths lanes := by
  apply List.ext_getElem
  · simp [busMultComplexOutputWidths]
  · intro i hi1 hi2
    have hi : i < lanes.length := by simpa [busMultComplexOutputWidths] using hi2
    simp [busMultComplexLaneValue,cmOutput,BusMultComplexLane.cmultCfg,busMultComplexAt,
      busMultComplexOutputWidths,List.getElem?_eq_getElem hi, two_mul]

theorem busMultComplexOutput_width (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t : ℕ) :
    (busMultComplexOutput lanes L x y t).ty.w = (busMultComplexOutputWidths lanes).sum := by
  simp [busMultComplexOutput,List.map_map,Function.comp_def,bmcOutputWidths]

/-- Every packed outer field is exactly its generated nested cmult result. -/
theorem busMultComplexOutput_field (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t i : ℕ) (hi : i < lanes.length) :
    Casper.field (busMultComplexOutputWidths lanes) (busMultComplexOutput lanes L x y t).bits i =
      (busMultComplexLaneValue lanes L x y t i).bits := by
  let vs := (List.range lanes.length).map (fun j => busMultComplexLaneValue lanes L x y t j)
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact busMultComplexLaneValue_fitted lanes L x y t j
  have hw : busMultComplexOutputWidths lanes = (vs.map (fun v => (v.bits,v.ty.w))).map Prod.snd := by
    simpa [vs,List.map_map,Function.comp_def] using (bmcOutputWidths lanes L x y t).symm
  change Casper.field (busMultComplexOutputWidths lanes) (Casper.concat (vs.map fun v => (v.bits,v.ty.w))) i = _
  rw [hw,Casper.field_concat _ hf i (by simp [vs,hi])]
  simp [vs]

private theorem bmcConcat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits = 0 := h v (by simp)
    have ht : ∀ x ∈ vs, x.bits = 0 := by intro x hx; exact h x (by simp [hx])
    simp [Casper.concat,hv,ih ht]

/-- Before the total datapath latency, the whole packed output is zero. -/
theorem busMultComplexOutput_startup (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t : ℕ) (ht : t < L.total) :
    busMultComplexOutput lanes L x y t = ⟨{w := (busMultComplexOutputWidths lanes).sum},0⟩ := by
  have hz : (busMultComplexOutput lanes L x y t).bits = 0 := by
    change Casper.concat (((List.range lanes.length).map (fun i => busMultComplexLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w)) = 0
    apply bmcConcat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busMultComplexLaneValue,delayed_of_lt 0 _ ht,cmOutput_zero]
  have hw := busMultComplexOutput_width lanes L x y t
  cases h : busMultComplexOutput lanes L x y t with
  | mk ty bits =>
    cases ht' : ty with
    | mk w a bp b =>
      simp [h,ht'] at hw hz
      simp [busMultComplexOutput] at h
      simp_all

end Casper.Blocks
