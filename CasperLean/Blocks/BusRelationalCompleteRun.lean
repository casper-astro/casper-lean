import CasperLean.Blocks.BusRelationalCompleteGraph
import CasperLean.Blocks.BusRelationalCompleteCollect
import CasperLean.Blocks.BusMuxCompletePacking
import CasperLean.Blocks.BusRelationalCompleteValues
import CasperLean.Blocks.BusDelayCompleteAllWidths
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev RelStream := Array (Option TV)
abbrev RelStreams := Array RelStream

def busRelationalFullRunAt (outs : RelStreams) (T q : ℕ) : RelStream :=
  outs[q]?.getD (Array.replicate (T+1) none)

def busRelationalFullRunInput (ins : RelStreams) (T k : ℕ) : RelStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busRelationalFullRunA (r : BusRelationalChecked) (ins : RelStreams) (T : ℕ) : RelStreams :=
  runBlockStreams ins T (busRelationalCompleteSplit r.a) [busRelationalFullRunInput ins T 0]
def busRelationalFullRunB (r : BusRelationalChecked) (ins : RelStreams) (T : ℕ) : RelStreams :=
  runBlockStreams ins T (busRelationalCompleteSplit r.b) [busRelationalFullRunInput ins T 1]
def busRelationalFullRunEn (r : BusRelationalChecked) (ins : RelStreams) (T : ℕ) : RelStreams :=
  runBlockStreams ins T (busRelationalCompleteEnSplit r.components) [busRelationalFullRunInput ins T 2]
def busRelationalFullRunCompare (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T q : ℕ) : RelStreams :=
  runBlockStreams ins T (if p.en then enabledRelational r.relation p.latency else .relational r.relation.mode p.latency)
    ([busRelationalFullRunAt (busRelationalFullRunA r ins T) T (q%r.a.length),
      busRelationalFullRunAt (busRelationalFullRunB r ins T) T (q%r.b.length)] ++
      if p.en then [busRelationalFullRunAt (busRelationalFullRunEn r ins T) T q] else [])
def busRelationalFullRunPack (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) : RelStreams :=
  runBlockStreams ins T (bussifyPrim r.components)
    ((List.range r.components).map fun q => busRelationalFullRunAt (busRelationalFullRunCompare r p ins T q) T 0)
def busRelationalFullRunMisc (p : BusRelationalP) (ins : RelStreams) (T : ℕ) : RelStreams :=
  runBlockStreams ins T (.delay p.latency true)
    [busRelationalFullRunInput ins T (2+(if p.en then 1 else 0))]

def busRelationalForward (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T i : ℕ) : RelStreams :=
  (forwardPrefix (busRelationalCompleteDrawing r p) ins T
    (busRelationalCompleteLayout r p).size)[i]?.getD #[]

private theorem relPrim (r : BusRelationalChecked) (p : BusRelationalP) (i : ℕ)
    (hi : i<(busRelationalCompleteLayout r p).size) :
    indexedPrim (busRelationalCompletePrims r p) i=busRelationalCompletePrim r p i := by
  simp [indexedPrim,busRelationalCompletePrims,hi]

private theorem relSize (r : BusRelationalChecked) (p : BusRelationalP) :
    (busRelationalCompletePrims r p).size=(busRelationalCompleteLayout r p).size := by
  simp [busRelationalCompletePrims]

private theorem relSources_prefix (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T i : ℕ) (hi : i<(busRelationalCompleteLayout r p).size) :
    forwardSources (busRelationalCompleteDrawing r p) T
      (forwardPrefix (busRelationalCompleteDrawing r p) ins T i) i =
    (List.range (busRelationalCompletePrim r p i).arity).map fun j =>
      forwardRead T (forwardPrefix (busRelationalCompleteDrawing r p) ins T
        (busRelationalCompleteLayout r p).size) (busRelationalCompleteDrivers r p i j) := by
  rw [busRelationalCompleteDrawing,forwardSources_indexedDrawing _ _ _ T _ i
    (by simpa [relSize] using hi) (busRelational_complete_topological r p),relPrim r p i hi]
  apply List.map_congr_left
  intro j hj
  cases hd : busRelationalCompleteDrivers r p i j with
  | none => rfl
  | some sq =>
    obtain ⟨s,q⟩ := sq
    have hs := busRelational_complete_topological r p i (by simpa [relSize] using hi)
      j (by simpa [relPrim r p i hi] using List.mem_range.mp hj) s q hd
    simp [forwardRead,forwardPrefix_get _ ins T i s hs,
      forwardPrefix_get _ ins T (busRelationalCompleteLayout r p).size s (by omega),
      busRelationalCompleteDrawing]

/-- Every node equation follows from the actual indexed source graph and its
proved topological execution, without a supplied local/output contract. -/
theorem busRelational_forward_node (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T i : ℕ) (hi : i<(busRelationalCompleteLayout r p).size) :
    busRelationalForward r p ins T i =
      runBlockStreams ins T (busRelationalCompletePrim r p i)
        ((List.range (busRelationalCompletePrim r p i).arity).map fun j =>
          match busRelationalCompleteDrivers r p i j with
          | none => Array.replicate (T+1) none
          | some (s,q) => busRelationalFullRunAt (busRelationalForward r p ins T s) T (q-1)) := by
  unfold busRelationalForward
  rw [forwardPrefix_get _ ins T _ i hi]
  simp only [Option.getD_some]
  rw [show runPrim (busRelationalCompleteDrawing r p) i=busRelationalCompletePrim r p i by
    rw [busRelationalCompleteDrawing,runPrim_indexedDrawing,relPrim r p i hi]]
  rw [relSources_prefix r p ins T i hi]
  congr 1


private theorem rel_input_prim (r : BusRelationalChecked) (p : BusRelationalP) (i : ℕ)
    (hi : i<2+(busRelationalCompleteLayout r p).e+(busRelationalCompleteLayout r p).m) :
    busRelationalCompletePrim r p i=.inport (i+1) := by
  cases he : p.en <;> cases hm : p.misc
  all_goals simp [busRelationalCompleteLayout,BusRelationalLayout.e,BusRelationalLayout.m,he,hm] at hi
  all_goals interval_cases i <;> simp [busRelationalCompletePrim,busRelationalCompleteLayout,
    BusRelationalLayout.e,BusRelationalLayout.m,he,hm]

theorem busRelational_forward_input (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T i : ℕ)
    (hi : i<2+(busRelationalCompleteLayout r p).e+(busRelationalCompleteLayout r p).m) :
    busRelationalForward r p ins T i=#[busRelationalFullRunInput ins T i] := by
  have hsize : i<(busRelationalCompleteLayout r p).size := by
    have hp := r.components_positive
    cases he : p.en <;> cases hm : p.misc <;>
      simp_all [busRelationalCompleteLayout,BusRelationalLayout.size,BusRelationalLayout.pack,
        BusRelationalLayout.first,BusRelationalLayout.e,BusRelationalLayout.m] <;> omega
  rw [busRelational_forward_node r p ins T i hsize,rel_input_prim r p i hi]
  simp [Prim.arity,runBlockStreams,busRelationalFullRunInput]


private theorem rel_unary (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T i src q : ℕ) (prim : Prim)
    (hi : i<(busRelationalCompleteLayout r p).size)
    (hp : busRelationalCompletePrim r p i=prim) (ha : prim.arity=1)
    (hd : busRelationalCompleteDrivers r p i 0=some (src,q)) :
    busRelationalForward r p ins T i=runBlockStreams ins T prim
      [busRelationalFullRunAt (busRelationalForward r p ins T src) T (q-1)] := by
  rw [busRelational_forward_node r p ins T i hi,hp,ha]
  simp [hd]

local macro "rel_simp" : tactic => `(tactic|
  simp (disch := omega) [*,busRelationalCompletePrim,busRelationalCompleteDrivers,
    busRelationalCompleteLayout,BusRelationalLayout.splitA,BusRelationalLayout.splitB,
    BusRelationalLayout.splitEn,BusRelationalLayout.first,BusRelationalLayout.delayMisc,
    BusRelationalLayout.pack,BusRelationalLayout.out,BusRelationalLayout.miscOut,BusRelationalLayout.size,
    BusRelationalLayout.e,BusRelationalLayout.m] <;>
      (first | rfl | omega | (split_ifs <;> (try simp_all) <;> (first | rfl | omega))))

theorem busRelational_forward_splitA (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) :
    busRelationalForward r p ins T (busRelationalCompleteLayout r p).splitA=busRelationalFullRunA r ins T := by
  have hp := r.components_positive
  have hu := rel_unary r p ins T (busRelationalCompleteLayout r p).splitA 0 1
    (busRelationalCompleteSplit r.a)
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
    (by simp [busRelationalCompleteSplit,debusPrim,Prim.arity])
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
  rw [hu,busRelational_forward_input r p ins T 0 (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)]
  simp [busRelationalFullRunAt,busRelationalFullRunA]

theorem busRelational_forward_splitB (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) :
    busRelationalForward r p ins T (busRelationalCompleteLayout r p).splitB=busRelationalFullRunB r ins T := by
  have hp := r.components_positive
  have hu := rel_unary r p ins T (busRelationalCompleteLayout r p).splitB 1 1
    (busRelationalCompleteSplit r.b)
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
    (by simp [busRelationalCompleteSplit,debusPrim,Prim.arity])
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
  rw [hu,busRelational_forward_input r p ins T 1 (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)]
  simp [busRelationalFullRunAt,busRelationalFullRunB]

theorem busRelational_forward_splitEn (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) (hen : p.en=true) :
    busRelationalForward r p ins T (busRelationalCompleteLayout r p).splitEn=busRelationalFullRunEn r ins T := by
  have hp := r.components_positive
  have hu := rel_unary r p ins T (busRelationalCompleteLayout r p).splitEn 2 1
    (busRelationalCompleteEnSplit r.components)
    (by cases hm : p.misc <;> rel_simp)
    (by cases hm : p.misc <;> rel_simp)
    (by simp [busRelationalCompleteEnSplit,Prim.arity])
    (by cases hm : p.misc <;> rel_simp)
  rw [hu,busRelational_forward_input r p ins T 2 (by cases hm : p.misc <;> rel_simp)]
  simp [busRelationalFullRunAt,busRelationalFullRunEn]


theorem busRelational_forward_compare (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T q : ℕ) (hq : q<r.components) :
    busRelationalForward r p ins T ((busRelationalCompleteLayout r p).first+q)=
      busRelationalFullRunCompare r p ins T q := by
  have hp := r.components_positive
  have hsize : (busRelationalCompleteLayout r p).first+q<(busRelationalCompleteLayout r p).size := by
    cases he : p.en <;> cases hm : p.misc <;> rel_simp
  have hd0 : busRelationalCompleteDrivers r p ((busRelationalCompleteLayout r p).first+q) 0=
      some ((busRelationalCompleteLayout r p).splitA,q%r.a.length+1) := by
    cases he : p.en <;> cases hm : p.misc <;> rel_simp
  have hd1 : busRelationalCompleteDrivers r p ((busRelationalCompleteLayout r p).first+q) 1=
      some ((busRelationalCompleteLayout r p).splitB,q%r.b.length+1) := by
    cases he : p.en <;> cases hm : p.misc <;> rel_simp
  cases hen : p.en
  · have hprim : busRelationalCompletePrim r p ((busRelationalCompleteLayout r p).first+q)=
        .relational r.relation.mode p.latency := by cases hm : p.misc <;> rel_simp
    rw [busRelational_forward_node r p ins T _ hsize,hprim]
    simp only [Prim.arity,List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
      List.nil_append,List.cons_append,List.append_nil,hd0,hd1,Nat.add_sub_cancel]
    rw [busRelational_forward_splitA,busRelational_forward_splitB]
    simp [busRelationalFullRunCompare,hen]
  · have hprim : busRelationalCompletePrim r p ((busRelationalCompleteLayout r p).first+q)=
        enabledRelational r.relation p.latency := by cases hm : p.misc <;> rel_simp
    have hd2 : busRelationalCompleteDrivers r p ((busRelationalCompleteLayout r p).first+q) 2=
        some ((busRelationalCompleteLayout r p).splitEn,q+1) := by cases hm : p.misc <;> rel_simp
    rw [busRelational_forward_node r p ins T _ hsize,hprim]
    rw [show (enabledRelational r.relation p.latency).arity=3 from rfl]
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
      List.nil_append,List.cons_append,List.append_nil,hd0,hd1,hd2,Nat.add_sub_cancel]
    rw [busRelational_forward_splitA,busRelational_forward_splitB,busRelational_forward_splitEn r p ins T hen]
    simp [busRelationalFullRunCompare,hen]

theorem busRelational_forward_pack (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) :
    busRelationalForward r p ins T (busRelationalCompleteLayout r p).pack=busRelationalFullRunPack r p ins T := by
  have hp := r.components_positive
  have hsize : (busRelationalCompleteLayout r p).pack<(busRelationalCompleteLayout r p).size := by
    cases he : p.en <;> cases hm : p.misc <;> rel_simp
  have hprim : busRelationalCompletePrim r p (busRelationalCompleteLayout r p).pack=bussifyPrim r.components := by
    cases he : p.en <;> cases hm : p.misc <;> rel_simp
  have hd : ∀j<r.components,busRelationalCompleteDrivers r p (busRelationalCompleteLayout r p).pack j=
      some ((busRelationalCompleteLayout r p).first+j,1) := by
    intro j hj
    cases he : p.en <;> cases hm : p.misc <;> rel_simp
  rw [busRelational_forward_node r p ins T _ hsize,hprim]
  change runBlockStreams ins T (bussifyPrim r.components)
    ((List.range r.components).map _) = _
  unfold busRelationalFullRunPack
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [hd j (List.mem_range.mp hj)]
  rw [busRelational_forward_compare r p ins T j (List.mem_range.mp hj)]

theorem busRelational_forward_misc (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) (hmisc : p.misc=true) :
    busRelationalForward r p ins T (busRelationalCompleteLayout r p).delayMisc=busRelationalFullRunMisc p ins T := by
  have hp := r.components_positive
  have hu := rel_unary r p ins T (busRelationalCompleteLayout r p).delayMisc
    (2+(busRelationalCompleteLayout r p).e) 1 (.delay p.latency true)
    (by cases he : p.en <;> rel_simp)
    (by cases he : p.en <;> rel_simp)
    rfl
    (by cases he : p.en <;> rel_simp)
  rw [hu,busRelational_forward_input r p ins T _ (by cases he : p.en <;> rel_simp)]
  simp [busRelationalFullRunAt,busRelationalFullRunMisc,busRelationalCompleteLayout,BusRelationalLayout.e]
  rfl

def busRelationalFullRunOut (r : BusRelationalChecked) (p : BusRelationalP) (ins : RelStreams) (T : ℕ) : RelStreams :=
  runBlockStreams ins T (.outport 1) [busRelationalFullRunAt (busRelationalFullRunPack r p ins T) T 0]
def busRelationalFullRunMiscOut (p : BusRelationalP) (ins : RelStreams) (T : ℕ) : RelStreams :=
  runBlockStreams ins T (.outport 2) [busRelationalFullRunAt (busRelationalFullRunMisc p ins T) T 0]
def busRelationalFullRunStreams (r : BusRelationalChecked) (p : BusRelationalP) (ins : RelStreams) (T : ℕ) : RelStreams :=
  if p.misc then #[busRelationalFullRunAt (busRelationalFullRunOut r p ins T) T 0,
    busRelationalFullRunAt (busRelationalFullRunMiscOut p ins T) T 0]
  else #[busRelationalFullRunAt (busRelationalFullRunOut r p ins T) T 0]

theorem busRelational_forward_out (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) :
    busRelationalForward r p ins T (busRelationalCompleteLayout r p).out=busRelationalFullRunOut r p ins T := by
  have hp := r.components_positive
  have hu := rel_unary r p ins T (busRelationalCompleteLayout r p).out
    (busRelationalCompleteLayout r p).pack 1 (.outport 1)
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
    rfl
    (by cases he : p.en <;> cases hm : p.misc <;> rel_simp)
  rw [hu,busRelational_forward_pack]
  rfl

theorem busRelational_forward_miscOut (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) (hmisc : p.misc=true) :
    busRelationalForward r p ins T (busRelationalCompleteLayout r p).miscOut=busRelationalFullRunMiscOut p ins T := by
  have hp := r.components_positive
  have hu := rel_unary r p ins T (busRelationalCompleteLayout r p).miscOut
    (busRelationalCompleteLayout r p).delayMisc 1 (.outport 2)
    (by cases he : p.en <;> rel_simp)
    (by cases he : p.en <;> rel_simp)
    rfl
    (by cases he : p.en <;> rel_simp)
  rw [hu,busRelational_forward_misc r p ins T hmisc]
  rfl

def busRelationalOperand (ls : List BusExpandCheckedLane) (q : ℕ)
    (input : Option TV) : Option TV :=
  busExpandFieldSample (busExpandMixedLane (ls.map Subtype.val) q)
    (busExpandMixedOffset (ls.map Subtype.val) q) input

/-- Mixed signed/unsigned/Boolean source fields retain actual-MSB offsets and
all original fixed-point metadata, for every optional raw input width. -/
theorem busRelational_split_sample (ls : List BusExpandCheckedLane)
    (hk : ∀l∈ls,l.val.kind≠.ignored) (ins : RelStreams) (src : RelStream)
    (T t q : ℕ) (ht : t ≤ T) (hq : q<ls.length) :
    ((runBlockStreams ins T (busRelationalCompleteSplit ls) [src])[q]?.bind (·[t]?)).getD none=
      busRelationalOperand ls q (src[t]?.getD none) := by
  have hv : ∀l∈ls.map Subtype.val,l.Valid := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact x.property
  have hkept : ∀j∈List.range ls.length,
      (busExpandMixedLane (ls.map Subtype.val) j).kind.kept=true := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have hn : (ls[j]'hj').val.kind≠.ignored := hk _ (List.getElem_mem _)
    have hkn : (ls[j]'hj').val.kind.kept=true := by
      cases hkind : (ls[j]'hj').val.kind <;> simp_all [BusExpandMixedKind.kept]
    simpa [busExpandMixedLane,List.getElem?_eq_getElem hj'] using hkn
  have hfilter : (List.range ls.length).filter (fun j =>
      (busExpandMixedLane (ls.map Subtype.val) j).kind.kept)=List.range ls.length :=
    List.filter_eq_self.mpr hkept
  have hs := busExpand_mixed_sem_independent (ls.map Subtype.val) hv 64 T #[src]
  unfold busRelationalCompleteSplit debusPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by simpa using hq)]
  have he : busExpand ⟨false,0,ls.map (fun l => (l.val.width:ℤ)),ls.map (fun l => l.val.bp),
      ls.map (fun l => l.val.kind.code)⟩=busExpand (busExpandMixedParams (ls.map Subtype.val)) := by
    simp [busExpandMixedParams,List.map_map,Function.comp_def]
  rw [he,hs]
  unfold busExpandIndependentStreams
  simp only [List.length_map]
  rw [hfilter]
  simp [hq,show t<T+1 by omega,busRelationalOperand]
def busRelationalRaw (ins : RelStreams) (k t : ℕ) : Option TV :=
  (ins[k]?.bind (·[t]?)).getD none

def busRelationalOperandA (r : BusRelationalChecked) (ins : RelStreams) (q t : ℕ) : Option TV :=
  busRelationalOperand r.a (q%r.a.length) (busRelationalRaw ins 0 t)
def busRelationalOperandB (r : BusRelationalChecked) (ins : RelStreams) (q t : ℕ) : Option TV :=
  busRelationalOperand r.b (q%r.b.length) (busRelationalRaw ins 1 t)
def busRelationalEnableSample (ins : RelStreams) (q t : ℕ) : Option TV :=
  busDelaySourceEnable q (busRelationalRaw ins 2 t)
def busRelationalEnableEvent (ins : RelStreams) (q t : ℕ) : Bool :=
  match busRelationalEnableSample ins q t with | none => false | some v => v.bits != 0

def busRelationalLaneSample (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ) : Option TV :=
  if p.en then servicedOutput p.latency (some ⟨{w:=1,bool:=true},0⟩)
    (fun s => busRelationalCompareSample r.relation (busRelationalOperandA r ins q s) (busRelationalOperandB r ins q s))
    (busRelationalEnableEvent ins q) t
  else busRelationalDisabledSample r.relation p.latency (busRelationalOperandA r ins q) (busRelationalOperandB r ins q) t

def busRelationalDataSample (r : BusRelationalChecked) (p : BusRelationalP) (ins : RelStreams) (t : ℕ) : Option TV :=
  busPackOptional ((List.range r.components).map fun q => busRelationalLaneSample r p ins q t)

theorem busRelational_runA_sample (r : BusRelationalChecked) (ins : RelStreams)
    (T t q : ℕ) (ht : t ≤ T) :
    (busRelationalFullRunAt (busRelationalFullRunA r ins T) T (q%r.a.length))[t]?.getD none=
      busRelationalOperandA r ins q t := by
  rw [busRelationalFullRunAt,run_sample_default]
  unfold busRelationalFullRunA
  rw [busRelational_split_sample r.a r.aKept ins _ T t _ ht (Nat.mod_lt q r.aNonempty)]
  simp [busRelationalFullRunInput,busRelationalOperandA,busRelationalRaw,show t<T+1 by omega]

theorem busRelational_runB_sample (r : BusRelationalChecked) (ins : RelStreams)
    (T t q : ℕ) (ht : t ≤ T) :
    (busRelationalFullRunAt (busRelationalFullRunB r ins T) T (q%r.b.length))[t]?.getD none=
      busRelationalOperandB r ins q t := by
  rw [busRelationalFullRunAt,run_sample_default]
  unfold busRelationalFullRunB
  rw [busRelational_split_sample r.b r.bKept ins _ T t _ ht (Nat.mod_lt q r.bNonempty)]
  simp [busRelationalFullRunInput,busRelationalOperandB,busRelationalRaw,show t<T+1 by omega]

theorem busRelational_runEn_sample (r : BusRelationalChecked) (ins : RelStreams)
    (T t q : ℕ) (ht : t ≤ T) (hq : q<r.components) :
    (busRelationalFullRunAt (busRelationalFullRunEn r ins T) T q)[t]?.getD none=
      busRelationalEnableSample ins q t := by
  rw [busRelationalFullRunAt,run_sample_default]
  unfold busRelationalFullRunEn busRelationalCompleteEnSplit
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ hq,
    busExpandEqualBool_sem r.components (by have := r.components_positive;omega) 64 T _]
  have hh := busDelay_enable_cycle r.components q (busRelationalRaw ins 2 t)
  simpa [busExpandEqualBoolStreams,busRelationalFullRunInput,busRelationalRaw,busRelationalEnableSample,
    hq,show t<T+1 by omega] using hh

theorem busRelational_disabled_congr (r : BusRelation) (L t : ℕ)
    (a a' b b' : ℕ→Option TV)
    (ha : ∀u ≤ t,a u=a' u) (hb : ∀u ≤ t,b u=b' u) :
    busRelationalDisabledSample r L a b t=busRelationalDisabledSample r L a' b' t := by
  simp only [busRelationalDisabledSample,ha t (by omega),hb t (by omega)]
  cases busRelationalCompareSample r (a' t) (b' t) <;>
    simp only [Option.bind_eq_bind,Option.bind_none,Option.bind_some]
  split_ifs <;> try rfl
  rw [ha (t-L) (by omega),hb (t-L) (by omega)]

/-- Actual comparator-child optional history, all six relations and all
runtime widths/types; enabled and ordinary startup remain explicitly distinct. -/
theorem busRelational_compare_sample (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T t q : ℕ) (ht : t ≤ T) (hq : q<r.components) :
    (busRelationalFullRunAt (busRelationalFullRunCompare r p ins T q) T 0)[t]?.getD none=
      busRelationalLaneSample r p ins q t := by
  rw [busRelationalFullRunAt,run_sample_default]
  unfold busRelationalFullRunCompare
  cases hen : p.en
  · simp only [hen,Bool.false_eq_true,ite_false,List.append_nil]
    rw [busRelational_disabled_runBlockStreams r.relation p.latency T t ins _ _ ht]
    unfold busRelationalLaneSample
    simp only [hen,Bool.false_eq_true,ite_false]
    apply busRelational_disabled_congr
    · intro u hu
      exact busRelational_runA_sample r ins T u q (by omega)
    · intro u hu
      exact busRelational_runB_sample r ins T u q (by omega)
  · simp only [hen,ite_true,List.cons_append,List.nil_append]
    unfold enabledRelational
    rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)]
    rw [← delayEnInput_eq_sample,enabledRelationalSem_serviced r.relation p.latency _ T t ht]
    unfold busRelationalLaneSample
    simp only [hen,ite_true]
    apply servicedOutput_congr
    · intro u hu
      have ha := busRelational_runA_sample r ins T u q (by omega)
      have hb := busRelational_runB_sample r ins T u q (by omega)
      simp only [enabledRelationalCompare,delayEnInput_eq_sample]
      simp [busRelationalCompareSample,ha,hb,BusRelation.evalComb]
    · intro u hu
      have he := busRelational_runEn_sample r ins T u q (by omega) hq
      simp [enabledRelationalCE,delayEnInput_eq_sample,he,busRelationalEnableEvent]
      cases busRelationalEnableSample ins q u <;> rfl

theorem busRelational_pack_sample (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T t : ℕ) (ht : t ≤ T) :
    (busRelationalFullRunAt (busRelationalFullRunPack r p ins T) T 0)[t]?.getD none=
      busRelationalDataSample r p ins t := by
  let srcs := (List.range r.components).map fun q =>
    busRelationalFullRunAt (busRelationalFullRunCompare r p ins T q) T 0
  have hs : (List.range r.components).map (fun q => (srcs.toArray[q]?.bind (·[t]?)).getD none)=
      (List.range r.components).map (fun q => busRelationalLaneSample r p ins q t) := by
    apply List.map_congr_left
    intro q hq
    have hq' := List.mem_range.mp hq
    simpa [srcs,hq'] using busRelational_compare_sample r p ins T t q ht hq'
  have hp := busCreate_optional_sample r.components r.components_positive 64 T t srcs.toArray ht
  rw [hs] at hp
  rw [busRelationalFullRunAt,run_sample_default]
  unfold busRelationalFullRunPack bussifyPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)]
  exact hp

theorem busRelational_outport_sample (port : ℕ) (ins : RelStreams) (src : RelStream)
    (T t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T (.outport port) [src])[0]?.bind (·[t]?)).getD none=src[t]?.getD none := by
  simp [runBlockStreams,show t<T+1 by omega]

theorem busRelational_out_sample (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T t : ℕ) (ht : t ≤ T) :
    (busRelationalFullRunAt (busRelationalFullRunOut r p ins T) T 0)[t]?.getD none=
      busRelationalDataSample r p ins t := by
  rw [busRelationalFullRunAt,run_sample_default]
  unfold busRelationalFullRunOut
  rw [busRelational_outport_sample 1 ins _ T t ht,busRelational_pack_sample r p ins T t ht]

theorem busRelational_misc_sample (p : BusRelationalP) (ins : RelStreams)
    (T t : ℕ) (ht : t ≤ T) :
    (busRelationalFullRunAt (busRelationalFullRunMisc p ins T) T 0)[t]?.getD none=
      busDelayClockSample p.latency (busRelationalRaw ins (2+(if p.en then 1 else 0))) t := by
  simp [busRelationalFullRunAt,busRelationalFullRunMisc,runBlockStreams,busRelationalFullRunInput,
    busRelationalRaw,busDelayClockSample,show t<T+1 by omega,show t-p.latency<T+1 by omega]

theorem busRelational_miscOut_sample (p : BusRelationalP) (ins : RelStreams)
    (T t : ℕ) (ht : t ≤ T) :
    (busRelationalFullRunAt (busRelationalFullRunMiscOut p ins T) T 0)[t]?.getD none=
      busDelayClockSample p.latency (busRelationalRaw ins (2+(if p.en then 1 else 0))) t := by
  rw [busRelationalFullRunAt,run_sample_default]
  unfold busRelationalFullRunMiscOut
  rw [busRelational_outport_sample 2 ins _ T t ht,busRelational_misc_sample p ins T t ht]

theorem busRelational_forward_lookup (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T i : ℕ) (hi : i<(busRelationalCompleteLayout r p).size) :
    ((forwardPrefix (busRelationalCompleteDrawing r p) ins T
      (busRelationalCompleteLayout r p).size).map some)[i]! = some (busRelationalForward r p ins T i) := by
  have hs : i<(forwardPrefix (busRelationalCompleteDrawing r p) ins T
      (busRelationalCompleteLayout r p).size).size := by simpa using hi
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hs,busRelationalForward]

/-- Actual optimized parent execution of the explicit source graph equals the
proved child-stream composition, for arbitrary optional raw input histories. -/
theorem busRelational_complete_run (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) :
    (busRelationalCompleteDrawing r p).run ins T=busRelationalFullRunStreams r p ins T := by
  rw [busRelational_complete_forward,busRelational_complete_collect]
  have hout : (busRelationalCompleteLayout r p).out<(busRelationalCompleteLayout r p).size := by
    simp only [BusRelationalLayout.out,BusRelationalLayout.size]
    omega
  rw [busRelational_forward_lookup r p ins T _ hout,busRelational_forward_out]
  cases hm : p.misc
  · simp [busRelationalFullRunStreams,hm,busRelationalFullRunAt]
  · have hmis : (busRelationalCompleteLayout r p).miscOut<(busRelationalCompleteLayout r p).size := by
      simp [busRelationalCompleteLayout,BusRelationalLayout.miscOut,BusRelationalLayout.size,BusRelationalLayout.m,hm]
    rw [busRelational_forward_lookup r p ins T _ hmis,busRelational_forward_miscOut r p ins T hm]
    simp [busRelationalFullRunStreams,hm,busRelationalFullRunAt]

/-- Complete independent arithmetic/CE-history public data contract: no
runtime width, metadata, operand-presence, or CE-history exclusions. -/
theorem busRelational_complete_data (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T t : ℕ) (ht : t ≤ T) :
    (((busRelationalCompleteDrawing r p).run ins T)[0]?.bind (·[t]?)).getD none=
      busRelationalDataSample r p ins t := by
  rw [busRelational_complete_run]
  cases hm : p.misc <;>
    simpa [busRelationalFullRunStreams,hm] using busRelational_out_sample r p ins T t ht

/-- Miscellaneous output runs independently of all data/CE presence, holds and
comparison modes; its exact ordinary delay includes zero and startup metadata. -/
theorem busRelational_complete_misc (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T t : ℕ) (ht : t ≤ T) (hmisc : p.misc=true) :
    (((busRelationalCompleteDrawing r p).run ins T)[1]?.bind (·[t]?)).getD none=
      busDelayClockSample p.latency (busRelationalRaw ins (2+(if p.en then 1 else 0))) t := by
  rw [busRelational_complete_run]
  simpa [busRelationalFullRunStreams,hmisc] using busRelational_miscOut_sample p ins T t ht

/-- Exact physical output shape is a consequence of the source graph. -/
theorem busRelational_complete_output_count (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T : ℕ) :
    ((busRelationalCompleteDrawing r p).run ins T).size=if p.misc then 2 else 1 := by
  rw [busRelational_complete_run]
  cases hm : p.misc <;> simp [busRelationalFullRunStreams,hm]

end Casper.Blocks
