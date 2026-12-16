/- Actual generated bus_scale correctness. Scale changes each lane's binary point;
   bus_create then packs raw bits and erases the lane metadata. -/
import CasperLean.Blocks.BusArith
import CasperLean.Blocks.BusParamLemmas
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.BusAlgebra
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

/-- One explicit arithmetic input lane and its unrestricted integer scale factor. -/
structure BusScaleLane where
  input : BusExpandLane
  factor : ℤ
  deriving Repr

def BusScaleLane.Valid (a : BusScaleLane) : Prop := a.input.Valid

def BusScaleLane.scaledTy (a : BusScaleLane) : Ty :=
  {a.input.ty with bp := a.input.bp - a.factor}

/-- Full-length explicit parameter vectors, with optional complex duplication. -/
def busScaleParams (lanes : List BusScaleLane) (cmplx misc : Bool) : BusScaleP :=
  ⟨lanes.map (fun a => (a.input.width : ℤ)), lanes.map (fun a => a.input.bp),
    lanes.map (fun a => if a.input.signed then 1 else 0), lanes.map (·.factor), cmplx, misc⟩

def busScaleInputs (lanes : List BusScaleLane) : List BusExpandLane := lanes.map (·.input)
def busScaleWidths (lanes : List BusScaleLane) : List ℕ := lanes.map (fun a => a.input.width)

private def bsFactor (lanes : List BusScaleLane) (q : ℕ) : ℤ :=
  (lanes.map (·.factor)).getD q 0

private def bsName : BS → String
  | .din => "din" | .misci => "misci" | .debus => "debus" | .scale i => s!"scale{i}"
  | .bussify => "bussify" | .dout => "dout" | .misco => "misco"

private def bsSplit (lanes : List BusScaleLane) : Prim :=
  debusPrim (lanes.map (fun a => (a.input.width : ℤ))) (lanes.map (fun a => a.input.bp))
    (lanes.map (fun a => if a.input.signed then 1 else 0)) mat2str

/-- The explicit arithmetic-lane drawing, before the generator cleanup pass. -/
def busScaleDrawing (lanes : List BusScaleLane) (misc : Bool) : Netlist BS where
  blocks := [(.din,.inport 1)] ++ (if misc then [(.misci,.inport 2)] else []) ++
    [(.debus,bsSplit lanes)] ++
    (List.range lanes.length).map (fun q => (.scale (q+1), .scale (bsFactor lanes q))) ++
    [(.bussify,bussifyPrim lanes.length),(.dout,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.din,1,.debus,1⟩] ++
    (List.range lanes.length).map (fun q => ⟨.debus,q+1,.scale (q+1),1⟩) ++
    (List.range lanes.length).map (fun q => ⟨.scale (q+1),1,.bussify,q+1⟩) ++
    [⟨.bussify,1,.dout,1⟩] ++ (if misc then [⟨.misci,1,.misco,1⟩] else [])
  name := bsName

private theorem bs_fold_append {α β γ : Type} (l : List α) (a : List β) (b : List γ)
    (f : α → β) (g : α → γ) :
    l.foldl (fun s x => (s.1 ++ [f x], s.2 ++ [g x])) (a,b) =
      (a ++ l.map f, b ++ l.map g) := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

private theorem bs_forIn {α β : Type} (xs : List α) (s : β) (f : α → β → β) :
    (forIn xs s (fun a b => Except.ok (ForInStep.yield (f a b))) : Except String β) =
      Except.ok (xs.foldl (fun b a => f a b) s) := by
  change (forIn xs s (fun a b => pure (ForInStep.yield (f a b))) : Except String β) = _
  rw [List.forIn_pure_yield_eq_foldl]
  rfl

/-- Exact normalization of explicit full-length vectors through the actual generator. -/
theorem busScale_explicit_generate (lanes : List BusScaleLane) (misc : Bool)
    (hn : 0 < lanes.length) :
    busScale (busScaleParams lanes false misc) = .ok (busScaleDrawing lanes misc).clean := by
  have hnil : lanes ≠ [] := by intro h; simp [h] at hn
  have hr (f : BusScaleLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  cases misc <;>
    simp [busScale, busScaleParams, busScaleDrawing, bsSplit, bsFactor, hnil, bind, pure, Except.bind, Except.pure,
      compCount_four, hr, bs_forIn, bs_fold_append,
      List.append_assoc] <;> rfl

private theorem bs_mem_blocks (lanes : List BusScaleLane) (misc : Bool) (v : BS × Prim) :
    v ∈ (busScaleDrawing lanes misc).blocks ↔
      v = (.din,.inport 1) ∨ (misc = true ∧ v = (.misci,.inport 2)) ∨
      v = (.debus,bsSplit lanes) ∨
      (∃ q < lanes.length, v = (.scale (q+1),.scale (bsFactor lanes q))) ∨
      v = (.bussify,bussifyPrim lanes.length) ∨ v = (.dout,.outport 1) ∨
      (misc = true ∧ v = (.misco,.outport 2)) := by
  cases misc <;> simp [busScaleDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem bs_mem_wires (lanes : List BusScaleLane) (misc : Bool) (w : Wire BS) :
    w ∈ (busScaleDrawing lanes misc).wires ↔
      w = ⟨.din,1,.debus,1⟩ ∨
      (∃ q < lanes.length, w = ⟨.debus,q+1,.scale (q+1),1⟩) ∨
      (∃ q < lanes.length, w = ⟨.scale (q+1),1,.bussify,q+1⟩) ∨
      w = ⟨.bussify,1,.dout,1⟩ ∨ (misc = true ∧ w = ⟨.misci,1,.misco,1⟩) := by
  cases misc <;> simp [busScaleDrawing, List.mem_map, List.mem_range] <;> aesop

private def bsPrimSpec (lanes : List BusScaleLane) : BS → Prim
  | .din => .inport 1 | .misci => .inport 2 | .debus => bsSplit lanes
  | .scale k => .scale (bsFactor lanes (k-1))
  | .bussify => bussifyPrim lanes.length | .dout => .outport 1 | .misco => .outport 2

private theorem bs_mem_spec (lanes : List BusScaleLane) (misc : Bool) (v : BS × Prim)
    (hv : v ∈ (busScaleDrawing lanes misc).blocks) : v.2 = bsPrimSpec lanes v.1 := by
  rcases (bs_mem_blocks lanes misc v).mp hv with rfl | ⟨_,rfl⟩ | rfl | ⟨q,_,rfl⟩ |
    rfl | rfl | ⟨_,rfl⟩ <;> simp [bsPrimSpec]

private theorem bs_prim_of_mem (lanes : List BusScaleLane) (misc : Bool) (b : BS)
    (hb : (b,bsPrimSpec lanes b) ∈ (busScaleDrawing lanes misc).blocks) :
    (busScaleDrawing lanes misc).prim b = some (bsPrimSpec lanes b) := by
  apply (busScaleDrawing lanes misc).prim_of_unique b (bsPrimSpec lanes b) hb
  intro v hv he
  rw [bs_mem_spec lanes misc v hv, he]

private theorem bs_prim_din (lanes : List BusScaleLane) (misc : Bool) :
    (busScaleDrawing lanes misc).prim .din = some (.inport 1) := by
  apply bs_prim_of_mem
  simp [busScaleDrawing, bsPrimSpec]

private theorem bs_prim_misci (lanes : List BusScaleLane) :
    (busScaleDrawing lanes true).prim .misci = some (.inport 2) := by
  apply bs_prim_of_mem
  simp [busScaleDrawing, bsPrimSpec]

private theorem bs_prim_split (lanes : List BusScaleLane) (misc : Bool) :
    (busScaleDrawing lanes misc).prim .debus = some (bsSplit lanes) := by
  apply bs_prim_of_mem
  simp [busScaleDrawing, bsPrimSpec]

private theorem bs_prim_scale (lanes : List BusScaleLane) (misc : Bool) (q : ℕ)
    (hq : q < lanes.length) :
    (busScaleDrawing lanes misc).prim (.scale (q+1)) = some (.scale (bsFactor lanes q)) := by
  have h := bs_prim_of_mem lanes misc (.scale (q+1))
  apply h
  simp [busScaleDrawing, bsPrimSpec, List.mem_map, hq]

private theorem bs_prim_join (lanes : List BusScaleLane) (misc : Bool) :
    (busScaleDrawing lanes misc).prim .bussify = some (bussifyPrim lanes.length) := by
  apply bs_prim_of_mem
  simp [busScaleDrawing, bsPrimSpec]

private theorem bs_prim_dout (lanes : List BusScaleLane) (misc : Bool) :
    (busScaleDrawing lanes misc).prim .dout = some (.outport 1) := by
  apply bs_prim_of_mem
  simp [busScaleDrawing, bsPrimSpec]

private theorem bs_prim_misco (lanes : List BusScaleLane) :
    (busScaleDrawing lanes true).prim .misco = some (.outport 2) := by
  apply bs_prim_of_mem
  simp [busScaleDrawing, bsPrimSpec]

private def bsDriverSpec : BS → ℕ → Option (BS × ℕ)
  | .debus, _ => some (.din,1)
  | .scale k, _ => some (.debus,k)
  | .bussify, p => some (.scale p,1)
  | .dout, _ => some (.bussify,1)
  | .misco, _ => some (.misci,1)
  | _, _ => none

private theorem bs_wire_spec (lanes : List BusScaleLane) (misc : Bool) (w : Wire BS)
    (hw : w ∈ (busScaleDrawing lanes misc).wires) :
    bsDriverSpec w.dst w.dp = some (w.src,w.sp) := by
  rcases (bs_mem_wires lanes misc w).mp hw with rfl | ⟨q,_,rfl⟩ | ⟨q,_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> rfl

private theorem bs_driver_of_mem (lanes : List BusScaleLane) (misc : Bool) (w : Wire BS)
    (hw : w ∈ (busScaleDrawing lanes misc).wires) :
    (busScaleDrawing lanes misc).driver w.dst w.dp = some (w.src,w.sp) := by
  apply (busScaleDrawing lanes misc).driver_of_unique w.dst w.dp w.src w.sp hw
  intro v hv hd hp
  have h := bs_wire_spec lanes misc v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bs_wire_spec lanes misc w hw))

private theorem bs_driver_split (lanes : List BusScaleLane) (misc : Bool) :
    (busScaleDrawing lanes misc).driver .debus 1 = some (.din,1) := by
  apply bs_driver_of_mem lanes misc ⟨.din,1,.debus,1⟩
  simp [busScaleDrawing]

private theorem bs_driver_scale (lanes : List BusScaleLane) (misc : Bool) (q : ℕ)
    (hq : q < lanes.length) :
    (busScaleDrawing lanes misc).driver (.scale (q+1)) 1 = some (.debus,q+1) := by
  apply bs_driver_of_mem lanes misc ⟨.debus,q+1,.scale (q+1),1⟩
  simp [busScaleDrawing, List.mem_map, hq]

private theorem bs_driver_join (lanes : List BusScaleLane) (misc : Bool) (q : ℕ)
    (hq : q < lanes.length) :
    (busScaleDrawing lanes misc).driver .bussify (q+1) = some (.scale (q+1),1) := by
  apply bs_driver_of_mem lanes misc ⟨.scale (q+1),1,.bussify,q+1⟩
  simp [busScaleDrawing, List.mem_map, hq]

private theorem bs_driver_dout (lanes : List BusScaleLane) (misc : Bool) :
    (busScaleDrawing lanes misc).driver .dout 1 = some (.bussify,1) := by
  apply bs_driver_of_mem lanes misc ⟨.bussify,1,.dout,1⟩
  simp [busScaleDrawing]

private theorem bs_driver_misco (lanes : List BusScaleLane) :
    (busScaleDrawing lanes true).driver .misco 1 = some (.misci,1) := by
  apply bs_driver_of_mem lanes true ⟨.misci,1,.misco,1⟩
  simp [busScaleDrawing]

/-- Every block survives the actual generator's cleanup pass. -/
theorem busScaleDrawing_clean (lanes : List BusScaleLane) (misc : Bool) :
    (busScaleDrawing lanes misc).clean = busScaleDrawing lanes misc := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    rcases (bs_mem_blocks lanes misc (b,p)).mp hb with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
      h | h | ⟨hm,h⟩ <;> cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have hj0 : j = 0 := by simpa [bsSplit, debusPrim, Prim.arity] using hj
      subst j
      simp [bs_driver_split]
    · have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [bs_driver_scale lanes misc q hq]
    · have hj' : j < lanes.length := by simpa [bussifyPrim, Prim.arity] using hj
      simp [bs_driver_join lanes misc j hj']
    · have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [bs_driver_dout]
    · have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      subst misc
      simp [bs_driver_misco]
  · intro b p hb
    rcases (bs_mem_blocks lanes misc (b,p)).mp hb with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
      h | h | ⟨hm,h⟩ <;> cases h
    · exact ⟨⟨.din,1,.debus,1⟩, by simp [busScaleDrawing], Or.inl rfl⟩
    · exact ⟨⟨.misci,1,.misco,1⟩, by simp [busScaleDrawing, hm], Or.inl rfl⟩
    · exact ⟨⟨.din,1,.debus,1⟩, by simp [busScaleDrawing], Or.inr rfl⟩
    · refine ⟨⟨.debus,q+1,.scale (q+1),1⟩, ?_, Or.inr rfl⟩
      simp [busScaleDrawing, List.mem_map, hq]
    · exact ⟨⟨.bussify,1,.dout,1⟩, by simp [busScaleDrawing], Or.inl rfl⟩
    · exact ⟨⟨.bussify,1,.dout,1⟩, by simp [busScaleDrawing], Or.inr rfl⟩
    · exact ⟨⟨.misci,1,.misco,1⟩, by simp [busScaleDrawing, hm], Or.inr rfl⟩

/-- Exact successful generator result for nonempty explicit vectors. -/
theorem busScale_explicit_eq (lanes : List BusScaleLane) (misc : Bool) (hn : 0 < lanes.length) :
    busScale (busScaleParams lanes false misc) = .ok (busScaleDrawing lanes misc) := by
  rw [busScale_explicit_generate lanes misc hn, busScaleDrawing_clean]

private theorem bsInputs_valid (lanes : List BusScaleLane) (hv : ∀ a ∈ lanes, a.Valid) :
    ∀ a ∈ busScaleInputs lanes, a.Valid := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact hv b hb

private theorem bs_eval_split (lanes : List BusScaleLane) (misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid)
    (inp : ℕ → ℕ → Option TV) (v : TV) (g t q : ℕ) (hq : q < lanes.length)
    (hw : v.ty.w = (busScaleWidths lanes).sum) (hx : inp 1 t = some v) :
    (busScaleDrawing lanes misc).eval inp (g+2) t .debus (q+1) =
      some ⟨(lanes[q]'hq).input.ty, field (busScaleWidths lanes) v.bits q⟩ := by
  apply (busScaleDrawing lanes misc).eval_lib_unary_value inp (bs_prim_split lanes misc)
    (bs_driver_split lanes misc) (g+1) t (q+1) v _
  · rw [(busScaleDrawing lanes misc).eval_inport inp (bs_prim_din lanes misc)]
    exact hx
  · intro ins hv
    have h := busExpand_sem_value (busScaleInputs lanes) (by simpa [busScaleInputs] using hn)
      (bsInputs_valid lanes hval) q 64 t t (by simpa [busScaleInputs] using hq) (Nat.le_refl t) ins v
      (by simpa [busExpandWidths, busScaleInputs, busScaleWidths, List.map_map, Function.comp_def] using hw) hv
    simpa [bsSplit, debusPrim, busScaleInputs, busExpandParams, busScaleWidths, busExpandWidths,
      List.map_map, Function.comp_def] using h

/-- Per-lane typed result: scale changes only the binary point, by subtracting
its unrestricted integer factor. Raw bits, width, and signedness are unchanged. -/
theorem busScaleDrawing_eval_lane (lanes : List BusScaleLane) (misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid)
    (inp : ℕ → ℕ → Option TV) (v : TV) (g t q : ℕ) (hq : q < lanes.length)
    (hw : v.ty.w = (busScaleWidths lanes).sum) (hx : inp 1 t = some v) :
    (busScaleDrawing lanes misc).eval inp (g+3) t (.scale (q+1)) 1 =
      some ⟨(lanes[q]'hq).scaledTy, field (busScaleWidths lanes) v.bits q⟩ := by
  rw [(busScaleDrawing lanes misc).eval_unary0 inp (bs_prim_scale lanes misc q hq)
    (bs_driver_scale lanes misc q hq) rfl rfl rfl rfl (by intro n h; cases h)]
  rw [bs_eval_split lanes misc hn hval inp v g t q hq hw hx]
  simp [Prim.evalComb, BusScaleLane.scaledTy, BusExpandLane.ty, bsFactor,
    List.getElem?_eq_getElem hq]


/-- The packed result discards all lane arithmetic metadata. -/
def busScaleOutput (lanes : List BusScaleLane) (x : ℕ) : TV :=
  ⟨{w := (busScaleWidths lanes).sum}, x % 2^(busScaleWidths lanes).sum⟩

private def bsScaled (lanes : List BusScaleLane) (x q : ℕ) : TV :=
  ⟨(lanes.getD q ⟨⟨0,0,false⟩,0⟩).scaledTy, field (busScaleWidths lanes) x q⟩

private theorem bsScaled_widths (lanes : List BusScaleLane) (x : ℕ) :
    (List.range lanes.length).map (fun q => (bsScaled lanes x q).ty.w) = busScaleWidths lanes := by
  apply List.ext_getElem
  · simp [busScaleWidths]
  · intro i hi hj
    have h : i < lanes.length := by simpa using hi
    simp [bsScaled, BusScaleLane.scaledTy, BusExpandLane.ty, busScaleWidths,
      List.getElem?_eq_getElem h]

private theorem bsScaled_fields (lanes : List BusScaleLane) (x : ℕ) :
    (List.range lanes.length).map (fun q => ((bsScaled lanes x q).bits, (bsScaled lanes x q).ty.w)) =
      busFields (busScaleWidths lanes) x := by
  apply List.ext_getElem
  · simp [busFields,busScaleWidths]
  · intro i hi hj
    have h : i < lanes.length := by simpa using hi
    simp [bsScaled, BusScaleLane.scaledTy, BusExpandLane.ty, busFields,busScaleWidths,
      List.getElem?_eq_getElem h]

private theorem bs_eval_join (lanes : List BusScaleLane) (misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid)
    (inp : ℕ → ℕ → Option TV) (v : TV) (g t : ℕ)
    (hw : v.ty.w = (busScaleWidths lanes).sum) (hx : inp 1 t = some v) :
    (busScaleDrawing lanes misc).eval inp (g+4) t .bussify 1 =
      some (busScaleOutput lanes v.bits) := by
  apply (busScaleDrawing lanes misc).eval_lib_values inp (bs_prim_join lanes misc)
    (g+3) t 1 (bsScaled lanes v.bits) _
  · intro q hq
    rw [bs_driver_join lanes misc q hq]
    simpa [bsScaled,List.getElem?_eq_getElem hq] using
      busScaleDrawing_eval_lane lanes misc hn hval inp v g t q hq hw hx
  · intro ins hv
    have h := busCreate_sem_value lanes.length hn 64 t t ins (bsScaled lanes v.bits)
      (Nat.le_refl t) hv
    simpa [bussifyPrim,bsScaled_widths,bsScaled_fields,concat_busFields,busScaleOutput] using h

/-- Arbitrary legal explicit lanes and arbitrary integer factors preserve the low
packed-bus bits. Both nested libraries use their proved actual optimized runners. -/
theorem busScaleDrawing_eval (lanes : List BusScaleLane) (misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid)
    (inp : ℕ → ℕ → Option TV) (v : TV) (g t : ℕ)
    (hw : v.ty.w = (busScaleWidths lanes).sum) (hx : inp 1 t = some v) :
    (busScaleDrawing lanes misc).eval inp (g+5) t .dout 1 =
      some (busScaleOutput lanes v.bits) := by
  rw [(busScaleDrawing lanes misc).eval_outport inp (bs_prim_dout lanes misc)
    (bs_driver_dout lanes misc)]
  exact bs_eval_join lanes misc hn hval inp v g t hw hx

/-- Existence and correctness for the actual generated explicit-vector block,
including either setting of the optional miscellaneous passthrough. -/
theorem busScale_explicit_correct (lanes : List BusScaleLane) (misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid) :
    ∃ nl, busScale (busScaleParams lanes false misc) = .ok nl ∧
      ∀ (inp : ℕ → ℕ → Option TV) (v : TV) (f t : ℕ), 5 ≤ f →
        v.ty.w = (busScaleWidths lanes).sum → inp 1 t = some v →
        nl.eval inp f t .dout 1 = some (busScaleOutput lanes v.bits) := by
  refine ⟨busScaleDrawing lanes misc, busScale_explicit_eq lanes misc hn, ?_⟩
  intro inp v f t hf hw hx
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hf
  simpa [Nat.add_comm] using busScaleDrawing_eval lanes misc hn hval inp v g t hw hx

/-- The successful generated netlist has the packed-bus contract at any sufficient fuel. -/
theorem busScale_explicit_eval (lanes : List BusScaleLane) (misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid)
    (nl : Netlist BS) (hg : busScale (busScaleParams lanes false misc) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (v : TV) (f t : ℕ) (hf : 5 ≤ f)
    (hw : v.ty.w = (busScaleWidths lanes).sum) (hx : inp 1 t = some v) :
    nl.eval inp f t .dout 1 = some (busScaleOutput lanes v.bits) := by
  rw [busScale_explicit_eq lanes misc hn] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hf
  simpa [Nat.add_comm] using busScaleDrawing_eval lanes misc hn hval inp v g t hw hx

/-- Every field of the output is exactly the corresponding input field. -/
theorem busScaleOutput_field (lanes : List BusScaleLane) (x q : ℕ) (hq : q < lanes.length) :
    field (busScaleWidths lanes) (busScaleOutput lanes x).bits q = field (busScaleWidths lanes) x q := by
  have h := field_concat (busFields (busScaleWidths lanes) x)
    (busFields_fits (busScaleWidths lanes) x) q (by simpa [busFields,busScaleWidths] using hq)
  rw [busFields_widths,concat_busFields] at h
  simpa [busFields,busScaleWidths,busScaleOutput] using h

/-- Raw output bits always fit their declared packed width. -/
theorem busScaleOutput_fitted (lanes : List BusScaleLane) (x : ℕ) :
    (busScaleOutput lanes x).bits < 2^(busScaleOutput lanes x).ty.w := by
  exact Nat.mod_lt _ (by positivity)

/-- A fitted input bus is preserved exactly, independently of all scale factors. -/
theorem busScaleOutput_bits_of_fit (lanes : List BusScaleLane) (x : ℕ)
    (hx : x < 2^(busScaleWidths lanes).sum) : (busScaleOutput lanes x).bits = x := by
  exact Nat.mod_eq_of_lt hx

/-- The miscellaneous channel is a direct passthrough, including absent values. -/
theorem busScale_explicit_misc (lanes : List BusScaleLane) (hn : 0 < lanes.length)
    (nl : Netlist BS) (hg : busScale (busScaleParams lanes false true) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (g t : ℕ) : nl.eval inp (g+2) t .misco 1 = inp 2 t := by
  rw [busScale_explicit_eq lanes true hn] at hg
  cases Except.ok.inj hg
  rw [(busScaleDrawing lanes true).eval_outport inp (bs_prim_misco lanes) (bs_driver_misco lanes)]
  exact (busScaleDrawing lanes true).eval_inport inp (bs_prim_misci lanes) g t 1


/-- Complex mode repeats each lane's type and scale factor for its real/imaginary pair. -/
def busScaleExpanded (lanes : List BusScaleLane) (cmplx : Bool) : List BusScaleLane :=
  if cmplx then lanes.flatMap (fun a => [a,a]) else lanes

private theorem bsExpanded_map (lanes : List BusScaleLane) (f : BusScaleLane → ℤ) :
    (busScaleExpanded lanes true).map f = dup (lanes.map f) := by
  simp [busScaleExpanded,dup,List.map_flatMap,List.flatMap_map]

private theorem bsExpanded_length (lanes : List BusScaleLane) :
    (busScaleExpanded lanes true).length = 2*lanes.length := by
  simp [busScaleExpanded,List.length_flatMap,Nat.mul_comm]

private theorem bsExpanded_nonempty (lanes : List BusScaleLane) (cmplx : Bool)
    (hn : 0 < lanes.length) : 0 < (busScaleExpanded lanes cmplx).length := by
  cases cmplx
  · exact hn
  · rw [bsExpanded_length]; omega

private theorem bsExpanded_valid (lanes : List BusScaleLane) (cmplx : Bool)
    (hv : ∀ a ∈ lanes, a.Valid) : ∀ a ∈ busScaleExpanded lanes cmplx, a.Valid := by
  cases cmplx
  · exact hv
  · intro a ha
    simp [busScaleExpanded] at ha
    exact hv a ha

/-- Actual complex expansion is exactly the explicit drawing for paired lanes. -/
theorem busScale_complex_eq (lanes : List BusScaleLane) (misc : Bool) (hn : 0 < lanes.length) :
    busScale (busScaleParams lanes true misc) = .ok (busScaleDrawing (busScaleExpanded lanes true) misc) := by
  have hnil : lanes ≠ [] := by intro h; simp [h] at hn
  have hr (f : BusScaleLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  have hlen : (dup (lanes.map (fun a => (a.input.width : ℤ)))).length =
      (busScaleExpanded lanes true).length := by rw [← bsExpanded_map]; simp
  rw [← busScaleDrawing_clean (busScaleExpanded lanes true) misc]
  cases misc <;>
    simp [busScale,busScaleParams,busScaleDrawing,bsSplit,bsFactor,hnil,bind,pure,
      Except.bind,Except.pure,compCount_four,hr,bs_forIn,bs_fold_append,
      List.append_assoc,bsExpanded_map,hlen] <;> rfl

/-- Unified generator success for real and complex explicit-vector modes. -/
theorem busScale_generate (lanes : List BusScaleLane) (cmplx misc : Bool) (hn : 0 < lanes.length) :
    busScale (busScaleParams lanes cmplx misc) = .ok (busScaleDrawing (busScaleExpanded lanes cmplx) misc) := by
  cases cmplx
  · exact busScale_explicit_eq lanes misc hn
  · exact busScale_complex_eq lanes misc hn

/-- Actual generated packed result for either real or complex lane expansion. -/
theorem busScale_eval (lanes : List BusScaleLane) (cmplx misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid)
    (nl : Netlist BS) (hg : busScale (busScaleParams lanes cmplx misc) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (v : TV) (f t : ℕ) (hf : 5 ≤ f)
    (hw : v.ty.w = (busScaleWidths (busScaleExpanded lanes cmplx)).sum) (hx : inp 1 t = some v) :
    nl.eval inp f t .dout 1 = some (busScaleOutput (busScaleExpanded lanes cmplx) v.bits) := by
  rw [busScale_generate lanes cmplx misc hn] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hf
  simpa [Nat.add_comm] using busScaleDrawing_eval (busScaleExpanded lanes cmplx) misc
    (bsExpanded_nonempty lanes cmplx hn) (bsExpanded_valid lanes cmplx hval) inp v g t hw hx


/-- Generator success and data correctness in both real/complex modes and both
miscellaneous-port settings. The only effect of complex mode is paired lanes. -/
theorem busScale_correct (lanes : List BusScaleLane) (cmplx misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid) :
    ∃ nl, busScale (busScaleParams lanes cmplx misc) = .ok nl ∧
      ∀ (inp : ℕ → ℕ → Option TV) (v : TV) (f t : ℕ), 5 ≤ f →
        v.ty.w = (busScaleWidths (busScaleExpanded lanes cmplx)).sum → inp 1 t = some v →
        nl.eval inp f t .dout 1 = some (busScaleOutput (busScaleExpanded lanes cmplx) v.bits) := by
  refine ⟨busScaleDrawing (busScaleExpanded lanes cmplx) misc,
    busScale_generate lanes cmplx misc hn, ?_⟩
  intro inp v f t hf hw hx
  exact busScale_eval lanes cmplx misc hn hval _ (busScale_generate lanes cmplx misc hn)
    inp v f t hf hw hx

/-- The actual generated per-lane result retains signedness and width and changes
binary point to input binary point minus the factor, before the packer erases it. -/
theorem busScale_eval_lane (lanes : List BusScaleLane) (cmplx misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid)
    (nl : Netlist BS) (hg : busScale (busScaleParams lanes cmplx misc) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (v : TV) (g t q : ℕ)
    (hq : q < (busScaleExpanded lanes cmplx).length)
    (hw : v.ty.w = (busScaleWidths (busScaleExpanded lanes cmplx)).sum) (hx : inp 1 t = some v) :
    nl.eval inp (g+3) t (.scale (q+1)) 1 =
      some ⟨((busScaleExpanded lanes cmplx)[q]'hq).scaledTy,
        field (busScaleWidths (busScaleExpanded lanes cmplx)) v.bits q⟩ := by
  rw [busScale_generate lanes cmplx misc hn] at hg
  cases Except.ok.inj hg
  exact busScaleDrawing_eval_lane _ misc (bsExpanded_nonempty lanes cmplx hn)
    (bsExpanded_valid lanes cmplx hval) inp v g t q hq hw hx

/-- Every field in the generated result recovers its input field, independently
of scale factors, even for oversized input raw bits. -/
theorem busScale_eval_field (lanes : List BusScaleLane) (cmplx misc : Bool)
    (hn : 0 < lanes.length) (hval : ∀ a ∈ lanes, a.Valid)
    (nl : Netlist BS) (hg : busScale (busScaleParams lanes cmplx misc) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (v : TV) (f t q : ℕ) (hf : 5 ≤ f)
    (hq : q < (busScaleExpanded lanes cmplx).length)
    (hw : v.ty.w = (busScaleWidths (busScaleExpanded lanes cmplx)).sum) (hx : inp 1 t = some v) :
    (nl.eval inp f t .dout 1).map (fun z => field (busScaleWidths (busScaleExpanded lanes cmplx)) z.bits q) =
      some (field (busScaleWidths (busScaleExpanded lanes cmplx)) v.bits q) := by
  rw [busScale_eval lanes cmplx misc hn hval nl hg inp v f t hf hw hx]
  simp only [Option.map_some,busScaleOutput_field _ _ _ hq]

/-- The generated miscellaneous output is a direct passthrough in both modes. -/
theorem busScale_eval_misc (lanes : List BusScaleLane) (cmplx : Bool) (hn : 0 < lanes.length)
    (nl : Netlist BS) (hg : busScale (busScaleParams lanes cmplx true) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (g t : ℕ) : nl.eval inp (g+2) t .misco 1 = inp 2 t := by
  rw [busScale_generate lanes cmplx true hn] at hg
  cases Except.ok.inj hg
  rw [Netlist.eval_outport _ inp (bs_prim_misco _) (bs_driver_misco _)]
  exact Netlist.eval_inport _ inp (bs_prim_misci _) g t 1

end Casper.Blocks
