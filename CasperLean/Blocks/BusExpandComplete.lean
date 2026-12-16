import CasperLean.Blocks.BusExpandCompleteFields
import CasperLean.Blocks.BusExpandMixedErrorProofs
import CasperLean.Blocks.BusExpandEqualBoolRunProofs
import CasperLean.Core.OutputSinkRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Validated resolved lanes: validation is computed, not a correctness premise. -/
abbrev BusExpandCheckedLane := {l : BusExpandMixedLane // l.Valid}

def busExpandDecodeLane (w bp aty : ℤ) : Except String BusExpandCheckedLane := do
  if hw : w ≤ 0 then throw "Need non-zero output width!"
  else if hb : bp > w then throw "Binary point > output width makes no sense!"
  else
    let mk (k : BusExpandMixedKind) (hk : k ≠ .boolean) : BusExpandCheckedLane :=
      ⟨⟨w.toNat,bp,k⟩, by
        refine ⟨by dsimp;omega,by dsimp;omega,?_⟩
        intro h
        exact False.elim (hk h)⟩
    if aty=0 then return mk .unsigned (by decide)
    else if aty=1 then return mk .signed (by decide)
    else if aty=9 then return mk .ignored (by decide)
    else if aty=2 then
      if hf : w=1 ∧ bp=0 then return ⟨⟨1,0,.boolean⟩,by simp [BusExpandMixedLane.Valid]⟩
      else throw "Division width must be 1 and binary point 0 for Boolean Arithmetic type"
    else throw "Arithmetic type must be one of 0,1,2,9!"

def busExpandDecodeVector : List ℤ → List ℤ → List ℤ → Except String (List BusExpandCheckedLane)
  | [],_,_ => .ok []
  | w::ws,bp::bps,aty::ats => do
      let l ← busExpandDecodeLane w bp aty
      let ls ← busExpandDecodeVector ws bps ats
      return l::ls
  | _,_,_ => .error "Index exceeds the number of array elements"

/-- Full resolved raw-mask normalization. Equal mode consumes only first entries;
arbitrary mode broadcasts singleton BP/type vectors and permits empty widths. -/
def busExpandNormalize (p : BusExpandP) : Except String (List BusExpandCheckedLane) := do
  if p.equal then
    if p.outputNum≤0 then throw "Need one or more outputs!"
    let some w := p.outputWidth[0]? | throw "Index exceeds the number of array elements"
    let some bp := p.outputBinaryPt[0]? | throw "Index exceeds the number of array elements"
    let some aty := p.outputArithmeticType[0]? | throw "Index exceeds the number of array elements"
    let l ← busExpandDecodeLane w bp aty
    return List.replicate p.outputNum.toNat l
  else
    let ws := p.outputWidth
    let bps := p.outputBinaryPt
    let ats := p.outputArithmeticType
    if (ws.length≠bps.length ∧ bps.length≠1) ∨ (ws.length≠ats.length ∧ ats.length≠1) then
      throw "Division width, binary point and arithmetic type vectors must be the same length when using arbitrary divisions"
    let ats := if ats.length=1 then List.replicate ws.length (ats.getD 0 0) else ats
    let bps := if bps.length=1 then List.replicate ws.length (bps.getD 0 0) else bps
    busExpandDecodeVector ws bps ats

/-- Source mask switches. Prefix validity is the resolved result of MATLAB
isvarname, kept explicit aty the raw-language boundary; naming/show_format cannot
change data. Both validity results are modeled, including the source error. -/
structure BusExpandFullP where
  fields : BusExpandP
  toWorkspace : Bool := false
  toModelAsWell : Bool := false
  variablePrefix : String := "out"
  variablePrefixValid : Bool := true
  showFormat : Bool := true

/-- A workspace terminal has no public hardware port. Gateway Out hdl_port=no
is a value-preserving observation; its exact typed trace is recorded separately. -/
def busExpandWorkspacePrim : Prim → Prim :=
  sinkOutputPrim "built-in/To Workspace" []

def busExpandWorkspaceDrawing (nl : Netlist BE) : Netlist BE :=
  sinkOutPorts nl "built-in/To Workspace" []

/-- Exhausts the actual source's data primitives, excluding hidden tap outputs. -/
def BusExpandDataPrim : Prim → Prop
  | .inport _ | .sliceU .. | .reinterpret .. | .outport _ => True
  | _ => False

private theorem beMixedDataPrim (lanes : List BusExpandMixedLane) :
    ∀ b p, (b,p)∈(busExpandMixedDrawing lanes).clean.blocks → BusExpandDataPrim p := by
  by_cases hn : ∃ q<lanes.length, (busExpandMixedLane lanes q).kind.kept=true
  · rw [busExpandMixed_drawing_clean lanes hn]
    intro b p hp
    rcases (bmx_blocks_mem lanes (b,p)).mp hp with h|⟨q,hq,hk,h|⟨hb,h⟩|h⟩ <;>
      cases h <;> trivial
  · have hall : ∀ q<lanes.length, (busExpandMixedLane lanes q).kind.kept=false := by
      intro q hq
      cases h : (busExpandMixedLane lanes q).kind.kept
      · rfl
      · exact False.elim (hn ⟨q,hq,h⟩)
    rw [busExpandMixed_all_ignored_clean lanes hall]
    simp

private theorem beWorkspace_outNum_zero (p : Prim) (hp : BusExpandDataPrim p) :
    (match busExpandWorkspacePrim p with
      | .outport k => k
      | .tap b _ _ nin _ => b+nin-1
      | _ => 0)=0 := by
  cases p <;> simp [BusExpandDataPrim] at hp <;> rfl

/-- Actual workspace-only execution has zero public outputs. The source primitive
whitelist excludes taps; log values still reside in actual sink node execution. -/
theorem busExpand_workspace_only_run (nl : Netlist BE)
    (hp : ∀ b p, (b,p)∈nl.blocks → BusExpandDataPrim p)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandWorkspaceDrawing nl).run ins T = #[] := by
  rw [run_eq_schedule]
  unfold runCollect
  simp only [busExpandWorkspaceDrawing,sinkOutPorts,List.map_toArray,Array.toList_map,
    List.toList_toArray,List.map_map,Function.comp_def]
  have hmap : (nl.blocks.map fun x => match sinkOutputPrim "built-in/To Workspace" [] x.2 with
      | .outport k => k
      | .tap b _ _ nin _ => b+nin-1
      | _ => 0) = List.replicate nl.blocks.length 0 := by
    calc
      _ = nl.blocks.map (fun _ => (0:ℕ)) := by
        apply List.map_congr_left
        intro x hx
        exact beWorkspace_outNum_zero x.2 (hp x.1 x.2 hx)
      _ = _ := by simp
  have hfold : ∀ n, (List.replicate n 0).foldl max 0=0 := by
    intro n;induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using ih
  apply Array.eq_empty_of_size_eq_zero
  simp only [Array.size_map,List.size_toArray,List.length_map,List.length_range]
  exact (congrArg (List.foldl max 0) hmap).trans (hfold nl.blocks.length)

/-- Complete resolved model stores the public drawing and the data-producing
observation drawing. Workspace names and sampling/recording metadata are retained. -/
structure BusExpandFullModel where
  lanes : List BusExpandCheckedLane
  fieldsDrawing : Netlist BE
  publicDrawing : Netlist BE
  workspaceEnabled : Bool
  variablePrefix : String

def busExpandFull (p : BusExpandFullP) : Except String BusExpandFullModel := do
  let lanes ← busExpandNormalize p.fields
  if p.toWorkspace && !p.variablePrefixValid then throw "That is not a valid variable name!"
  let fields := (busExpandMixedDrawing (lanes.map Subtype.val)).clean
  return ⟨lanes,fields,
    if p.toWorkspace && !p.toModelAsWell then busExpandWorkspaceDrawing fields else fields,
    p.toWorkspace,p.variablePrefix⟩

/-- Observe every retained source division aty every clock (Decimation1, MaxInf,
FixptAsFi). Public outputs may be absent in workspace-only mode; trace is retained. -/
def BusExpandFullModel.workspaceTrace (m : BusExpandFullModel)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if m.workspaceEnabled then runCollect m.fieldsDrawing T (runSchedule m.publicDrawing ins T) else #[]

/-- All raw represented configurations either report the computed normalization/
prefix error or produce a model with a proved optimized data/logging contract.
No result of the public output or of a child step is assumed. -/
theorem busExpand_full_contract (p : BusExpandFullP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (∃ err, busExpandFull p=.error err) ∨
    ∃ m, busExpandFull p=.ok m ∧ m.variablePrefix=p.variablePrefix ∧
      m.workspaceEnabled=p.toWorkspace ∧ m.fieldsDrawing.run ins T = busExpandMixedStreams (m.lanes.map Subtype.val) ins T ∧
      m.publicDrawing.run ins T =
        (if p.toWorkspace && !p.toModelAsWell then #[] else
          busExpandMixedStreams (m.lanes.map Subtype.val) ins T) ∧
      m.workspaceTrace ins T =
        (if p.toWorkspace then busExpandMixedStreams (m.lanes.map Subtype.val) ins T else #[]) := by
  cases hn : busExpandNormalize p.fields with
  | error err => exact Or.inl ⟨err,by simp [busExpandFull,hn,bind,pure,Except.bind,Except.pure]⟩
  | ok lanes =>
    have hv : ∀ l ∈ lanes.map Subtype.val, l.Valid := by
      intro l hl
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      exact a.property
    have hfields : ((busExpandMixedDrawing (lanes.map Subtype.val)).clean).run ins T =
        busExpandMixedStreams (lanes.map Subtype.val) ins T := by
      have h := busExpandMixed_sem_all (lanes.map Subtype.val) hv 0 T ins
      rw [busExpandMixed_generate_clean _ hv] at h
      exact h
    by_cases hp : p.toWorkspace && !p.variablePrefixValid
    · exact Or.inl ⟨"That is not a valid variable name!",by simp [busExpandFull,hn,hp,bind,pure,Except.bind,Except.pure];rfl⟩
    · let m : BusExpandFullModel := ⟨lanes,(busExpandMixedDrawing (lanes.map Subtype.val)).clean,
        if p.toWorkspace && !p.toModelAsWell then
          busExpandWorkspaceDrawing ((busExpandMixedDrawing (lanes.map Subtype.val)).clean)
        else (busExpandMixedDrawing (lanes.map Subtype.val)).clean,
        p.toWorkspace,p.variablePrefix⟩
      refine Or.inr ⟨m,by simp [busExpandFull,hn,hp,m,bind,pure,Except.bind,Except.pure],rfl,rfl,hfields,?_,?_⟩
      · dsimp [m]
        split
        · exact busExpand_workspace_only_run _ (beMixedDataPrim _) ins T
        · exact hfields
      · cases hws : p.toWorkspace <;> cases hmd : p.toModelAsWell <;>
          simp [BusExpandFullModel.workspaceTrace,m,hws,hmd,busExpandWorkspaceDrawing,
            runCollect_sinkOutPorts_trace,← run_eq_schedule] <;> exact hfields


/-- Complete independent optional trace contract for every raw represented mask
configuration and every input width/type/history. Includes workspace-only,
dual logging/public, ordinary output, all ignored, empty and error branches. -/
theorem busExpand_full_complete (p : BusExpandFullP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (∃ err, busExpandFull p=.error err) ∨
    ∃ m, busExpandFull p=.ok m ∧ m.variablePrefix=p.variablePrefix ∧
      m.workspaceEnabled=p.toWorkspace ∧ m.fieldsDrawing.run ins T=busExpandIndependentStreams (m.lanes.map Subtype.val) ins T ∧
      m.publicDrawing.run ins T=
        (if p.toWorkspace && !p.toModelAsWell then #[] else
          busExpandIndependentStreams (m.lanes.map Subtype.val) ins T) ∧
      m.workspaceTrace ins T=
        (if p.toWorkspace then busExpandIndependentStreams (m.lanes.map Subtype.val) ins T else #[]) := by
  rcases busExpand_full_contract p ins T with h|⟨m,hg,hn,he,hf,hp,hw⟩
  · exact Or.inl h
  · have hv : ∀ l∈m.lanes.map Subtype.val, l.Valid := by
      intro l hl
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      exact a.property
    have hstreams := busExpand_streams_independent (m.lanes.map Subtype.val) hv ins T
    exact Or.inr ⟨m,hg,hn,he,hf.trans hstreams,by simpa only [hstreams] using hp,by simpa only [hstreams] using hw⟩

/-- UI formatting has a proved formal erasure; topology switches remain explicit. -/
theorem busExpand_show_format_erased (p : BusExpandFullP) (b : Bool) :
    busExpandFull {p with showFormat:=b}=busExpandFull p := rfl

/-- Source observations keep original blockNum rather than compressed port rank:
discarded divisions leave intentional gaps in workspace variable names. -/
def BusExpandFullModel.workspaceNames (m : BusExpandFullModel) : Array String :=
  (busExpandMixedRetained (m.lanes.map Subtype.val)).toArray.map fun q =>
    m.variablePrefix ++ "_" ++ toString (m.lanes.length-q)

/-- Precise representation relation at the external raw-language boundary.
Only consistent prefix/result pairs represent actual isvarname resolution;
inconsistent pairs remain an explicit mathematical extension, not a source claim. -/
def BusExpandFullP.ResolvedPrefix (isvarname : String → Bool) (p : BusExpandFullP) : Prop :=
  p.variablePrefixValid=isvarname p.variablePrefix


/-- One active source observation interface: public ports except when workspace
is the sole destination. Dual mode is separately specified on both interfaces. -/
def BusExpandFullModel.dataTrace (p : BusExpandFullP) (m : BusExpandFullModel)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if p.toWorkspace && !p.toModelAsWell then m.workspaceTrace ins T else m.publicDrawing.run ins T

/-- Every retained source division has a useful present legal execution witness
for EVERY successfully normalized raw configuration and arbitrary clock. Empty/
all-discarded configurations have no such output, as the exact shape theorem says. -/
theorem busExpand_full_productive (p : BusExpandFullP) (m : BusExpandFullModel)
    (hg : busExpandFull p=.ok m) (q : ℕ) (hq : q < m.lanes.length)
    (hk : (busExpandMixedLane (m.lanes.map Subtype.val) q).kind.kept=true)
    (T t : ℕ) (ht : t≤T) :
    ∃ (v : TV) (stream : Array (Option TV)) (y : TV),
      0<v.ty.w ∧ v.bits<2^v.ty.w ∧
      stream∈m.dataTrace p #[(List.range (T+1)).toArray.map (fun _ => some v)] T ∧
      stream[t]?.getD none=some y ∧ BusExpandFieldWord
        (busExpandMixedLane (m.lanes.map Subtype.val) q)
        (busExpandMixedOffset (m.lanes.map Subtype.val) q) v y := by
  obtain ⟨v,stream,y,hv,hbits,hs,hy,hword⟩ := busExpand_independent_productive
    (m.lanes.map Subtype.val) q (by simpa using hq) hk T t ht
  let ins := #[(List.range (T+1)).toArray.map (fun _ => some v)]
  rcases busExpand_full_complete p ins T with ⟨err,herr⟩|⟨other,ho,hname,hen,hf,hp,hw⟩
  · rw [hg] at herr
    cases herr
  · have heq : other=m := Except.ok.inj (ho.symm.trans hg)
    subst other
    have htrace : m.dataTrace p ins T=busExpandIndependentStreams (m.lanes.map Subtype.val) ins T := by
      unfold BusExpandFullModel.dataTrace
      cases hws : p.toWorkspace <;> cases hmd : p.toModelAsWell <;>
        simp only [hws,hmd,Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,
          Bool.false_eq_true,↓reduceIte] at hp hw ⊢ <;> assumption
    refine ⟨v,stream,y,hv,hbits,?_,hy,hword⟩
    change stream∈m.dataTrace p ins T
    rw [htrace]
    exact hs

/-- Exact counts/order and clock0..T sample slots for public and logging
interfaces, independently of absent/malformed input and all mask modes. -/
theorem busExpand_full_shape (p : BusExpandFullP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (∃ err, busExpandFull p=.error err) ∨
    ∃ m, busExpandFull p=.ok m ∧
      (m.publicDrawing.run ins T).size=
        (if p.toWorkspace && !p.toModelAsWell then 0 else m.workspaceNames.size) ∧
      (m.workspaceTrace ins T).size=(if p.toWorkspace then m.workspaceNames.size else 0) ∧
      (∀ stream∈m.publicDrawing.run ins T, stream.size=T+1) ∧
      (∀ stream∈m.workspaceTrace ins T, stream.size=T+1) := by
  rcases busExpand_full_complete p ins T with h|⟨m,hg,hn,he,hf,hp,hw⟩
  · exact Or.inl h
  · have hs := busExpand_independent_shape (m.lanes.map Subtype.val) ins T
    have hnames : m.workspaceNames.size=(busExpandMixedRetained (m.lanes.map Subtype.val)).length := by
      simp [BusExpandFullModel.workspaceNames]
    refine Or.inr ⟨m,hg,?_,?_,?_,?_⟩
    · rw [hp]
      split <;> simp [hnames] <;> exact hs.1
    · rw [hw]
      split <;> simp [hnames] <;> exact hs.1
    · rw [hp]
      split
      · simp
      · exact hs.2
    · rw [hw]
      split
      · exact hs.2
      · simp

/-- Public hierarchy wrapper for the full model; fuel has no hardware timing
meaning. Logging remains an observation of the very same actual graph states. -/
def busExpandFullNetlist (p : BusExpandFullP) : Except String (Netlist BE) :=
  (busExpandFull p).map (·.publicDrawing)

theorem busExpand_full_sem (p : BusExpandFullP) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpandFullNetlist p) ins T=
      match busExpandFull p with
      | .error _ => #[]
      | .ok m => m.publicDrawing.run ins T := by
  cases h : busExpandFull p <;> simp [busExpandFullNetlist,h,Netlist.sem] <;> rfl

/-- Every source-valid lane is accepted by the executable validator. -/
theorem busExpand_decode_checked (l : BusExpandCheckedLane) :
    busExpandDecodeLane l.val.width l.val.bp l.val.kind.code=.ok l := by
  rcases l with ⟨⟨w,bp,k⟩,hw,hbp,hbool⟩
  simp only at hw hbp
  cases k with
  | unsigned => simp [busExpandDecodeLane,BusExpandMixedKind.code,show w≠0 by omega,
      show ¬bp>(w:ℤ) by omega,pure,Except.pure]
  | signed => simp [busExpandDecodeLane,BusExpandMixedKind.code,show w≠0 by omega,
      show ¬bp>(w:ℤ) by omega,pure,Except.pure]
  | ignored => simp [busExpandDecodeLane,BusExpandMixedKind.code,show w≠0 by omega,
      show ¬bp>(w:ℤ) by omega,pure,Except.pure]
  | boolean =>
      obtain ⟨rfl,rfl⟩ := hbool rfl
      rfl

theorem busExpand_decode_vector_checked (ls : List BusExpandCheckedLane) :
    busExpandDecodeVector (ls.map fun l => (l.val.width:ℤ)) (ls.map fun l => l.val.bp)
      (ls.map fun l => l.val.kind.code)=.ok ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (busExpandDecodeLane l.val.width l.val.bp l.val.kind.code >>= fun x =>
      busExpandDecodeVector (ls.map fun l => (l.val.width:ℤ)) (ls.map fun l => l.val.bp)
        (ls.map fun l => l.val.kind.code) >>= fun xs => pure (x::xs)) = .ok (l::ls)
    rw [busExpand_decode_checked,ih]
    rfl

/-- Canonical effective vectors instantiate the actual raw-mask normalizer for
EVERY length/kind, including empty/allignored/Boolean and negative binary points. -/
theorem busExpand_normalize_checked (ls : List BusExpandCheckedLane) :
    busExpandNormalize (busExpandMixedParams (ls.map Subtype.val))=.ok ls := by
  cases ls with
  | nil => rfl
  | cons l ls =>
    cases ls with
    | nil => simpa [busExpandNormalize,busExpandMixedParams,bind,pure,Except.bind,Except.pure] using busExpand_decode_vector_checked [l]
    | cons k ks =>
      simpa only [busExpandNormalize,busExpandMixedParams,List.length_map,List.length_cons,
        List.map_map,Function.comp_def,show ¬(ks.length+2=1) by omega,
        show ¬(ks.length+2≠ks.length+2 ∧ ks.length+2≠1) by simp,
        Bool.false_eq_true,false_or,ite_false,bind,Except.bind,pure,Except.pure] using busExpand_decode_vector_checked (l::k::ks)

/-- Explicit admissible-domain witness for every valid effective vector and all
logging/public-output switches; the canonical legal prefix is out. -/
theorem busExpand_full_admissible (ls : List BusExpandCheckedLane) (workspace model : Bool) :
    ∃ m, busExpandFull ⟨busExpandMixedParams (ls.map Subtype.val),workspace,model,"out",true,true⟩=.ok m ∧
      m.lanes=ls := by
  refine ⟨⟨ls,(busExpandMixedDrawing (ls.map Subtype.val)).clean,
    if workspace && !model then busExpandWorkspaceDrawing ((busExpandMixedDrawing (ls.map Subtype.val)).clean)
      else (busExpandMixedDrawing (ls.map Subtype.val)).clean,
    workspace,"out"⟩,?_,rfl⟩
  simp only [busExpandFull, busExpand_normalize_checked]
  simp [bind,pure,Except.bind,Except.pure]

/-- Proved legacy correspondence on the complete existing mixed-lane domain,
including Boolean/discards/empty, without assuming a source/model output law. -/
theorem busExpand_full_legacy (ls : List BusExpandCheckedLane) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    ∃ m, busExpandFull ⟨busExpandMixedParams (ls.map Subtype.val),false,false,"out",true,true⟩=.ok m ∧
      m.publicDrawing.run ins T=Netlist.sem fuel (busExpand (busExpandMixedParams (ls.map Subtype.val))) ins T := by
  have hv : ∀ l∈ls.map Subtype.val, l.Valid := by
    intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact a.property
  refine ⟨⟨ls,(busExpandMixedDrawing (ls.map Subtype.val)).clean,
      (busExpandMixedDrawing (ls.map Subtype.val)).clean,false,"out"⟩,?_,?_⟩
  · simp only [busExpandFull, busExpand_normalize_checked]
    simp [bind,pure,Except.bind,Except.pure]
  · rw [busExpandMixed_generate_clean _ hv]
    rfl

/-- Equal-size mode is admitted at every positive count, not a selected instance. -/
theorem busExpand_normalize_equal_checked (N : ℕ) (hN : 0<N) (l : BusExpandCheckedLane) :
    busExpandNormalize ⟨true,N,[l.val.width],[l.val.bp],[l.val.kind.code]⟩=.ok (List.replicate N l) := by
  simp [busExpandNormalize,show N≠0 by omega,busExpand_decode_checked,
    bind,pure,Except.bind,Except.pure]

theorem busExpand_full_equal_admissible (N : ℕ) (hN : 0<N) (l : BusExpandCheckedLane)
    (workspace model : Bool) :
    ∃ m, busExpandFull ⟨⟨true,N,[l.val.width],[l.val.bp],[l.val.kind.code]⟩,
      workspace,model,"out",true,true⟩=.ok m ∧ m.lanes=List.replicate N l := by
  let ls := List.replicate N l
  refine ⟨⟨ls,(busExpandMixedDrawing (ls.map Subtype.val)).clean,
    if workspace && !model then busExpandWorkspaceDrawing ((busExpandMixedDrawing (ls.map Subtype.val)).clean)
      else (busExpandMixedDrawing (ls.map Subtype.val)).clean,workspace,"out"⟩,?_,rfl⟩
  simp [busExpandFull,busExpand_normalize_equal_checked N hN l,ls,bind,pure,Except.bind,Except.pure]

theorem busExpand_equal_nonpositive_error (n : ℤ) (hn : n≤0) (ws bps ats : List ℤ) :
    busExpandNormalize ⟨true,n,ws,bps,ats⟩=.error "Need one or more outputs!" := by
  simp [busExpandNormalize,hn,bind,Except.bind,throw,throwThe]
  rfl

end Casper.Blocks
