import CasperLean.Blocks.BusRegisterStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem busRegisterResolved_error (ws : List ℤ) (r e m : Bool)
    (hbad : ∃ w∈ws, w≤0) :
    busRegisterResolved ws r e m=.error "bus_register_init: invalid n_bits" := by
  obtain ⟨w,hw,hz⟩ := hbad
  have hn : ws≠[] := by intro h; simp [h] at hw
  have hp : ¬∀ v∈ws, 0<v := by intro h; have := h w hw;omega
  simp [busRegisterResolved,hn,hp]

theorem busRegisterResolved_positive (ws : List ℕ) (r e m : Bool)
    (hn : 0<ws.length) (hw : ∀ w∈ws, 0<w) (bound : ws.sum ≤ 2^53) :
    busRegisterResolved (ws.map Int.ofNat) r e m=.ok (BusRegister.drawing ws r e m) := by
  have hne : ws≠[] := by intro h;simp [h] at hn
  have hp : ∀ w∈ws.map Int.ofNat, (0:ℤ)<w := by
    intro v hv
    obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hv
    exact Int.natCast_pos.mpr (hw w hm)
  have hne' : ws.map Int.ofNat≠[] := by simpa using hne
  unfold busRegisterResolved
  rw [ite_eq_right hne',ite_eq_left hp]
  simp [List.map_map,Function.comp_def,BusRegister.fits_zero]
  exact bound

/-- Exhaustive configuration partition over signed integers; the empty success
has priority, then positivity, then total width. -/
theorem busRegisterResolved_configuration_coverage (ws : List ℤ) (r e m : Bool) :
    (ws=[] ∧ busRegisterResolved ws r e m=.ok BusRegister.empty) ∨
    ((∃ w∈ws, w≤0) ∧ busRegisterResolved ws r e m=.error "bus_register_init: invalid n_bits") ∨
    (ws≠[] ∧ (∀ w∈ws, 0<w) ∧
      ((2^53 < (ws.map Int.toNat).sum ∧ busRegisterResolved ws r e m =
          .error "Total bus width exceeds the exact integer range for Slice offsets") ∨
       ((ws.map Int.toNat).sum ≤ 2^53 ∧
        busRegisterResolved ws r e m=.ok (BusRegister.drawing (ws.map Int.toNat) r e m)))) := by
  by_cases hn : ws=[]
  · exact Or.inl ⟨hn,by simp [hn,busRegisterResolved]⟩
  · by_cases hp : ∀ w∈ws, 0<w
    · refine Or.inr (Or.inr ⟨hn,hp,?_⟩)
      by_cases h : (ws.map Int.toNat).sum ≤ 2^53
      · exact Or.inr ⟨h, by simp only [busRegisterResolved,ite_eq_right hn,ite_eq_left hp,BusRegister.fits_zero,h,↓reduceIte]⟩
      · exact Or.inl ⟨lt_of_not_ge h,by simp only [busRegisterResolved,ite_eq_right hn,ite_eq_left hp,BusRegister.fits_zero,h,↓reduceIte]⟩
    · have hb : ∃ w∈ws, w≤0 := by push Not at hp;exact hp
      exact Or.inr (Or.inl ⟨hb,busRegisterResolved_error ws r e m hb⟩)

theorem busRegisterResolved_empty_run (r e m : Bool) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busRegisterResolved [] r e m) ins T=#[] := by
  -- Reduce `Netlist.sem` definitionally rather than realizing its global
  -- equation lemmas in this family module.
  rw [busRegisterResolved_empty]
  show BusRegister.empty.run ins T=#[]
  simp [BusRegister.empty,Netlist.run]

/-- The checked raw integer mask covers negative/error cases before conversion
to natural widths; complex scaling preserves positivity and the empty vector. -/
theorem busRegister_widths_positive_iff (p : BusRegisterP) :
    (∀ w∈BusRegister.widths p, 0<w) ↔ ∀ w∈p.nBits, 0<w := by
  cases hc : p.cmplx <;> simp [BusRegister.widths,hc]

theorem busRegister_empty_iff (p : BusRegisterP) :
    BusRegister.widths p=[] ↔ p.nBits=[] := by simp [BusRegister.widths]

theorem busRegister_complex (p : BusRegisterP) (hc : p.cmplx=true) :
    busRegister p = busRegisterResolved (p.nBits.map (2*·)) p.reset p.enable p.misc := by
  simp [busRegister,BusRegister.widths,hc]

theorem busRegister_real (p : BusRegisterP) (hc : p.cmplx=false) :
    busRegister p = busRegisterResolved p.nBits p.reset p.enable p.misc := by
  simp [busRegister,BusRegister.widths,hc]

/-- Mask/library and initializer defaults are deliberately distinct. -/
theorem busRegister_defaults :
    busRegister busRegisterMaskDefault=.ok BusRegister.empty ∧
    BusRegister.widths busRegisterFallbackDefault=[16] ∧
    busRegister busRegisterFallbackDefault=.ok (BusRegister.drawing [16] true true true) := by
  constructor
  · rfl
  · constructor
    · rfl
    · simp [busRegister,busRegisterFallbackDefault,BusRegister.widths,busRegisterResolved,BusRegister.fitsOffsets]

namespace BusRegister

/-- Every actual public input number and its ordering, for every switch choice. -/
theorem input_ports (ws : List ℕ) (r e m : Bool) :
    (drawing ws r e m).blocks.filterMap (fun x => match x.2 with
      | .inport p => some p | _ => none) =
      [1] ++ (if r then [resetPort] else []) ++
      (if e then [enablePort r] else []) ++ (if m then [miscPort r e] else []) := by
  cases r <;> cases e <;> cases m <;>
    simp [drawing,nodes,prim,dataPrim,controlPrim]

/-- Only packed data and the optional one-clock misc sideband are public outputs. -/
theorem output_ports (ws : List ℕ) (r e m : Bool) :
    (drawing ws r e m).blocks.filterMap (fun x => match x.2 with
      | .outport p => some p | _ => none) = [1] ++ if m then [2] else [] := by
  cases r <;> cases e <;> cases m <;>
    simp [drawing,nodes,prim,dataPrim,controlPrim]

/-- Every lane has precisely the source's reset/enable primitive and ports,
with data followed by optional reset followed by optional enable. -/
theorem register_structure (ws : List ℕ) (r e m : Bool) (q : ℕ) (hq : q<ws.length) :
    (drawing ws r e m).blocks[index ws r e m (.reg q)]?=some (.reg q,.regRE r e 0) ∧
    (drawing ws r e m).driver (.reg q) 1=some (.dinExpand,q+1) ∧
    (r=true → (drawing ws r e m).driver (.reg q) 2=some (.rstExpand,q+1)) ∧
    (e=true → (drawing ws r e m).driver (.reg q) (2+(if r then 1 else 0))=
      some (.enExpand,q+1)) := by
  have hk : Node.reg q∈nodes ws r e m := by simp [nodes,hq]
  refine ⟨get_block ws r e m (.reg q) hk,?_,?_,?_⟩
  · simpa [deps] using driver ws r e m (.reg q) hk 0 (by simp [deps])
  · intro hr;subst r
    simpa [deps] using driver ws true e m (.reg q) hk 1 (by simp [deps])
  · intro he;subst e
    cases r
    · simpa [deps] using driver ws false true m (.reg q) hk 1 (by simp [deps])
    · simpa [deps] using driver ws true true m (.reg q) hk 2 (by simp [deps])

/-- Misc wiring has no connection to the register controls or register outputs. -/
theorem misc_structure (ws : List ℕ) (r e : Bool) :
    (drawing ws r e true).blocks[index ws r e true .dmisc]?=some (.dmisc,.delay 1 true) ∧
    (drawing ws r e true).driver .dmisc 1=some (.misci,1) ∧
    (drawing ws r e true).driver .misco 1=some (.dmisc,1) := by
  refine ⟨get_block ws r e true .dmisc (by simp [nodes]),?_,?_⟩
  · simpa [deps] using driver ws r e true .dmisc (by simp [nodes]) 0 (by simp [deps])
  · simpa [deps] using driver ws r e true .misco (by simp [nodes]) 0 (by simp [deps])

end BusRegister
end Casper.Blocks

namespace Casper.Blocks.BusRegister
open Casper.HW

def expandLabel (n : ℕ) : BE → String
  | .busIn => "bus_in"
  | .slice i => s!"slice{i}"
  | .reint i => s!"reinterpret{i}"
  | .out i =>
    let port := if i = 1 then "lsb_" ++ s!"out{i}" else s!"out{i}"
    if i = n then "msb_" ++ port else port

def createLabel : BC → String
  | .busOut => "bus_out" | .concat => "concatenate"
  | .inp i => s!"in{i}" | .reint i => s!"reinterpret{i}"

/-- Complete child graphs. A single lane gets both MSB and LSB prefixes.
The packer omits Concat only when there is one lane. -/
theorem child_graphs (n : ℕ) (hn : 0 < n) :
    busExpand ⟨true,n,[1],[0],[2]⟩ = .ok {
      blocks := [(.busIn,.inport 1)] ++ (List.range n).flatMap (fun q =>
        [(.slice (n-q),.sliceU 1 (-(q:ℤ)) true),(.out (n-q),.outport (q+1))])
      wires := (List.range n).flatMap (fun q =>
        [⟨.busIn,1,.slice (n-q),1⟩,⟨.slice (n-q),1,.out (n-q),1⟩])
      name := expandLabel n } ∧
    busCreate n = .ok {
      blocks := [(.busOut,.outport 1)] ++ (if n > 1 then [(.concat,.concat n)] else []) ++
        (List.range n).flatMap (fun q =>
          [(.inp (q+1),.inport (q+1)),(.reint (q+1),.reinterpret .unsigned 0)])
      wires := (if n > 1 then [⟨.concat,1,.busOut,1⟩] else []) ++
        (List.range n).flatMap (fun q => [⟨.inp (q+1),1,.reint (q+1),1⟩,
          if n > 1 then ⟨.reint (q+1),1,.concat,q+1⟩ else ⟨.reint (q+1),1,.busOut,1⟩])
      name := createLabel } := by
  rw [control_generate n hn,pack_generate n hn]
  exact ⟨rfl,rfl⟩

def splitGraph (ws : List ℕ) : Netlist BE where
  blocks := [(.busIn,.inport 1)] ++ (List.range ws.length).flatMap (fun q =>
    let k := ws.length-q
    [(.slice k,.sliceU (ws.getD q 0) (-((ws.take q).sum:ℤ)) false),
     (.reint k,.reinterpret .unsigned 0),(.out k,.outport (q+1))])
  wires := (List.range ws.length).flatMap (fun q =>
    let k := ws.length-q
    [⟨.busIn,1,.slice k,1⟩,⟨.slice k,1,.reint k,1⟩,⟨.reint k,1,.out k,1⟩])
  name := expandLabel ws.length

theorem data_graph (ws : List ℕ) (hn : 0 < ws.length) (hw : ∀ w∈ws, 0<w) :
    busExpand (busExpandParams (dataLanes ws)) = .ok (splitGraph ws) := by
  rw [data_generate ws hn hw]
  have hl : (dataLanes ws).length = ws.length := List.length_map _
  have hws : busExpandWidths (dataLanes ws) = ws := by
    simp [busExpandWidths,dataLanes,Function.comp_def]
  change Except.ok (α := Netlist BE) (ε := String) {
    blocks := [(.busIn,.inport 1)] ++ (List.range (dataLanes ws).length).flatMap (fun q =>
      let k := (dataLanes ws).length-q
      let a := (dataLanes ws).getD q ⟨0,0,false⟩
      [(.slice k,.sliceU a.width (-(((busExpandWidths (dataLanes ws)).take q).sum:ℤ)) false),
       (.reint k,.reinterpret (if a.signed then .signed else .unsigned) a.bp),
       (.out k,.outport (q+1))])
    wires := (List.range (dataLanes ws).length).flatMap (fun q =>
      let k := (dataLanes ws).length-q
      [⟨.busIn,1,.slice k,1⟩,⟨.slice k,1,.reint k,1⟩,⟨.reint k,1,.out k,1⟩])
    name := expandLabel (dataLanes ws).length } = _
  have hg (q : ℕ) : (dataLanes ws).getD q ⟨0,0,false⟩ = ⟨ws.getD q 0,0,false⟩ :=
    List.getD_map ws 0 (fun w => (⟨w,0,false⟩ : BusExpandLane))
  simp only [hl,hws,hg]
  rfl

end Casper.Blocks.BusRegister
