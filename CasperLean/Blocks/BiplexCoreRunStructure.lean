/- Actual synchronous biplex parent nodes in source creation order. -/
import CasperLean.Blocks.BiplexCoreStructure
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def bcsKeys (p : BiplexCoreP) : List BiplexNode :=
  [.sync,.shift,.pol1,.pol2,.constant] ++
    (List.range p.FFTSize).map (fun j => .stage (j+1)) ++
    [.out1,.out2,.ofOut,.syncOut]

def bcsPrim (p : BiplexCoreP) (children : ℕ → Netlist FSN) : BiplexNode → Prim
  | .sync => .inport 1
  | .shift => .inport 2
  | .pol1 => .inport 3
  | .pol2 => .inport 4
  | .constant => .constant {w:=p.nInputs} 0 "0"
  | .stage k => .lib "casper_library_ffts/fft_stage_n"
      (biplexCoreStageMask p k) 5 4 (fun ins T => (children k).run ins T)
  | .out1 => .outport 2
  | .out2 => .outport 3
  | .ofOut => .outport 4
  | .syncOut => .outport 1
  | _ => .inport 0

def bcsRaw (p : BiplexCoreP) (children : ℕ → Netlist FSN) : Netlist BiplexNode :=
  ⟨(bcsKeys p).map (fun k => (k,bcsPrim p children k)),
    biplexCoreWires p,biplexCoreName⟩

/-- Source nodes normalize to a fixed prefix, range-indexed stages, and physical outputs. -/
theorem bcsRaw_eq (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ha : p.async = false) :
    bcsRaw p children = biplexCoreRaw p (biplexCoreBoundStages p children) := by
  simp [bcsRaw,bcsKeys,bcsPrim,biplexCoreRaw,biplexCoreNodes,
    biplexCoreBoundStages,ha,List.map_append,List.map_map]

def bcsIndex (p : BiplexCoreP) : BiplexNode → ℕ
  | .sync => 0 | .shift => 1 | .pol1 => 2 | .pol2 => 3 | .constant => 4
  | .stage k => 4+k
  | .out1 => 5+p.FFTSize | .out2 => 6+p.FFTSize
  | .ofOut => 7+p.FFTSize | .syncOut => 8+p.FFTSize
  | _ => 0

@[simp] theorem bcsKeys_length (p : BiplexCoreP) :
    (bcsKeys p).length = 9+p.FFTSize := by
  simp [bcsKeys]
  omega

/-- The first five source blocks are present before every stage. -/
theorem bcsKeys_front (p : BiplexCoreP) :
    (bcsKeys p)[0]? = some .sync ∧
    (bcsKeys p)[1]? = some .shift ∧
    (bcsKeys p)[2]? = some .pol1 ∧
    (bcsKeys p)[3]? = some .pol2 ∧
    (bcsKeys p)[4]? = some .constant := by
  simp [bcsKeys]

theorem bcsKeys_stage (p : BiplexCoreP) (k : ℕ)
    (hk : 1 ≤ k) (hN : k ≤ p.FFTSize) :
    (bcsKeys p)[4+k]? = some (.stage k) := by
  have hq : k-1 < p.FFTSize := by omega
  have he : 4+k = 5+(k-1) := by omega
  rw [he]
  simp only [bcsKeys]
  rw [List.getElem?_append_left (by simp;omega)]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil]
  have hi : 5+(k-1)-(0+1+1+1+1+1)=k-1 := by omega
  rw [hi]
  simp [hq,Nat.sub_add_cancel hk]

theorem bcsKeys_out1 (p : BiplexCoreP) :
    (bcsKeys p)[5+p.FFTSize]? = some .out1 := by
  simp only [bcsKeys]
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil]
  have hi : 5+p.FFTSize-(0+1+1+1+1+1+p.FFTSize)=0 := by omega
  rw [hi]
  rfl

theorem bcsKeys_out2 (p : BiplexCoreP) :
    (bcsKeys p)[6+p.FFTSize]? = some .out2 := by
  simp only [bcsKeys]
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil]
  have hi : 6+p.FFTSize-(0+1+1+1+1+1+p.FFTSize)=1 := by omega
  rw [hi]
  rfl

theorem bcsKeys_ofOut (p : BiplexCoreP) :
    (bcsKeys p)[7+p.FFTSize]? = some .ofOut := by
  simp only [bcsKeys]
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil]
  have hi : 7+p.FFTSize-(0+1+1+1+1+1+p.FFTSize)=2 := by omega
  rw [hi]
  rfl

theorem bcsKeys_syncOut (p : BiplexCoreP) :
    (bcsKeys p)[8+p.FFTSize]? = some .syncOut := by
  simp only [bcsKeys]
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil]
  have hi : 8+p.FFTSize-(0+1+1+1+1+1+p.FFTSize)=3 := by omega
  rw [hi]
  rfl

theorem bcsKeys_index_get (p : BiplexCoreP) (key : BiplexNode)
    (hk : key ∈ bcsKeys p) :
    (bcsKeys p)[bcsIndex p key]? = some key := by
  cases key <;> try { simp [bcsKeys,bcsIndex] at hk ⊢ }
  case stage k =>
    simp [bcsKeys] at hk
    obtain ⟨j,hj,he⟩ := hk
    have hk1 : 1 ≤ k := by omega
    have hN : k ≤ p.FFTSize := by omega
    simpa [bcsIndex] using bcsKeys_stage p k hk1 hN
  case out1 => simpa [bcsIndex] using bcsKeys_out1 p
  case out2 => simpa [bcsIndex] using bcsKeys_out2 p
  case ofOut => simpa [bcsIndex] using bcsKeys_ofOut p
  case syncOut => simpa [bcsIndex] using bcsKeys_syncOut p

theorem bcs_index_cases (p : BiplexCoreP) (i : ℕ) (hi : i < 9+p.FFTSize) :
    i < 5 ∨ (∃ q < p.FFTSize, i = 5+q) ∨
      i = 5+p.FFTSize ∨ i = 6+p.FFTSize ∨
      i = 7+p.FFTSize ∨ i = 8+p.FFTSize := by
  by_cases h0 : i < 5
  · exact Or.inl h0
  by_cases hs : i < 5+p.FFTSize
  · exact Or.inr (Or.inl ⟨i-5,by omega,by omega⟩)
  omega

theorem bcs_index_at (p : BiplexCoreP) (i : ℕ)
    (hi : i < (bcsKeys p).length) :
    ((bcsKeys p)[i]?).map (bcsIndex p) = some i := by
  have hi' : i < 9+p.FFTSize := by simpa using hi
  rcases bcs_index_cases p i hi' with hfront | ⟨q,hq,rfl⟩ | rfl | rfl | rfl | rfl
  · interval_cases i <;> simp [bcsKeys,bcsIndex]
  · have hs := bcsKeys_stage p (q+1) (by omega) (by omega)
    simpa [bcsIndex,show 4+(q+1)=5+q by omega] using
      congrArg (Option.map (bcsIndex p)) hs
  · rw [bcsKeys_out1]; rfl
  · rw [bcsKeys_out2]; rfl
  · rw [bcsKeys_ofOut]; rfl
  · rw [bcsKeys_syncOut]; rfl

theorem bcsRaw_get (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (key : BiplexNode) (hk : key ∈ bcsKeys p) :
    (bcsRaw p children).blocks[bcsIndex p key]? =
      some (key,bcsPrim p children key) := by
  simp [bcsRaw,bcsKeys_index_get p key hk]

theorem bcsRaw_find (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (key : BiplexNode) (hk : key ∈ bcsKeys p) :
    (bcsRaw p children).blocks.toArray.findIdx? (·.1 = key) =
      some (bcsIndex p key) := by
  have hb := bcsRaw_get p children key hk
  obtain ⟨hi,hbi⟩ := List.getElem?_eq_some_iff.mp hb
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,by simpa using congrArg Prod.fst hbi,?_⟩
  intro j hj he
  have hjl : j < (bcsRaw p children).blocks.length := by omega
  have hj' : j < (bcsKeys p).length := by simpa [bcsRaw] using hjl
  have hidxj := bcs_index_at p j hj'
  have he' : ((bcsRaw p children).blocks[j]'hjl).1 = key := by simpa using he
  have hkval : (bcsKeys p)[j]'hj' = key := by
    simpa [bcsRaw] using he'
  simp only [List.getElem?_eq_getElem hj',Option.map_some,Option.some.injEq] at hidxj
  rw [hkval] at hidxj
  omega

/-- The source-to-destination dependency named by each physical input port. -/
def bcsSource (p : BiplexCoreP) : BiplexNode → ℕ → Option (BiplexNode × ℕ)
  | .stage k, 1 => some (if k=1 then (.pol1,1) else (.stage (k-1),1))
  | .stage k, 2 => some (if k=1 then (.pol2,1) else (.stage (k-1),2))
  | .stage k, 3 => some (if k=1 then (.constant,1) else (.stage (k-1),3))
  | .stage k, 4 => some (if k=1 then (.sync,1) else (.stage (k-1),4))
  | .stage _, 5 => some (.shift,1)
  | .out1, 1 => some (.stage p.FFTSize,1)
  | .out2, 1 => some (.stage p.FFTSize,2)
  | .ofOut, 1 => some (.stage p.FFTSize,3)
  | .syncOut, 1 => some (.stage p.FFTSize,4)
  | _, _ => none

private theorem bcs_wire_spec (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ha : p.async = false) (w : Wire BiplexNode)
    (hw : w ∈ (bcsRaw p children).wires) :
    bcsSource p w.dst w.dp = some (w.src,w.sp) := by
  simp only [bcsRaw,biplexCoreWires,List.mem_append] at hw
  rcases hw with ((hstage | hinit) | hout) | hasync
  · obtain ⟨j,hj,hjwire⟩ := List.mem_flatMap.mp hstage
    cases j with
    | zero => simp [biplexCoreStageWires] at hjwire
    | succ j =>
      have hk : ¬ j+1+1 ≤ 1 := by omega
      simp [biplexCoreStageWires,hk,ha] at hjwire
      rcases hjwire with rfl | rfl | rfl | rfl | rfl
      all_goals simp [bcsSource]
  · simp at hinit
    rcases hinit with rfl | rfl | rfl | rfl | rfl <;> simp [bcsSource]
  · simp at hout
    rcases hout with rfl | rfl | rfl | rfl <;> simp [bcsSource]
  · simp [ha] at hasync

private theorem bcs_driver_eq_source (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async = false)
    (key : BiplexNode) (q : ℕ)
    (hSome : ((bcsRaw p children).driver key q).isSome = true) :
    (bcsRaw p children).driver key q = bcsSource p key q := by
  unfold Netlist.driver
  cases hf : (bcsRaw p children).wires.find? (fun w => w.dst=key ∧ w.dp=q) with
  | none =>
    simp only [Netlist.driver,hf,Option.map_none,Option.isSome_none] at hSome
    cases hSome
  | some w =>
    have hw := List.mem_of_find?_eq_some hf
    have hp0 := List.find?_some hf
    have hp : w.dst=key ∧ w.dp=q := of_decide_eq_true hp0
    have hs := bcs_wire_spec p children ha w hw
    rw [hp.1,hp.2] at hs
    simp only [Option.map_some]
    exact hs.symm

theorem bcsRaw_driver_stage (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async = false)
    (k q : ℕ) (hk : 1 ≤ k) (hN : k ≤ p.FFTSize)
    (hq : 1 ≤ q ∧ q ≤ 5) :
    (bcsRaw p children).driver (.stage k) q = bcsSource p (.stage k) q := by
  apply bcs_driver_eq_source p children ha
  rw [bcsRaw_eq p children ha]
  exact biplexCore_stage_driver p (biplexCoreBoundStages p children) k q hk hN
    (by simpa [ha] using hq)

def bcsDepsAt (p : BiplexCoreP) : BiplexNode → List (BiplexNode × ℕ)
  | .stage k => if k=1 then
      [(.pol1,1),(.pol2,1),(.constant,1),(.sync,1),(.shift,1)]
    else [(.stage (k-1),1),(.stage (k-1),2),(.stage (k-1),3),
      (.stage (k-1),4),(.shift,1)]
  | .out1 => [(.stage p.FFTSize,1)]
  | .out2 => [(.stage p.FFTSize,2)]
  | .ofOut => [(.stage p.FFTSize,3)]
  | .syncOut => [(.stage p.FFTSize,4)]
  | _ => []

theorem bcsDepsAt_length (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (key : BiplexNode)
    (hk : key ∈ bcsKeys p) :
    (bcsDepsAt p key).length = (bcsPrim p children key).arity := by
  cases key <;> simp [bcsKeys] at hk <;>
    simp [bcsDepsAt,bcsPrim,Prim.arity]
  split_ifs <;> rfl

private theorem bcsRaw_driver_of_wire (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (w : Wire BiplexNode)
    (hw : w ∈ (bcsRaw p children).wires) :
    ((bcsRaw p children).driver w.dst w.dp).isSome = true := by
  unfold Netlist.driver
  cases hf : (bcsRaw p children).wires.find?
      (fun v => v.dst=w.dst ∧ v.dp=w.dp) with
  | none =>
    have hn := List.find?_eq_none.mp hf w hw
    simp at hn
  | some v => simp

theorem bcsRaw_driver_out1 (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false) :
    (bcsRaw p children).driver .out1 1 = some (.stage p.FFTSize,1) := by
  rw [bcs_driver_eq_source p children ha .out1 1]
  · rfl
  · exact bcsRaw_driver_of_wire p children ⟨.stage p.FFTSize,1,.out1,1⟩
      (by simp [bcsRaw,biplexCoreWires])

theorem bcsRaw_driver_out2 (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false) :
    (bcsRaw p children).driver .out2 1 = some (.stage p.FFTSize,2) := by
  rw [bcs_driver_eq_source p children ha .out2 1]
  · rfl
  · exact bcsRaw_driver_of_wire p children ⟨.stage p.FFTSize,2,.out2,1⟩
      (by simp [bcsRaw,biplexCoreWires])

theorem bcsRaw_driver_ofOut (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false) :
    (bcsRaw p children).driver .ofOut 1 = some (.stage p.FFTSize,3) := by
  rw [bcs_driver_eq_source p children ha .ofOut 1]
  · rfl
  · exact bcsRaw_driver_of_wire p children ⟨.stage p.FFTSize,3,.ofOut,1⟩
      (by simp [bcsRaw,biplexCoreWires])

theorem bcsRaw_driver_syncOut (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false) :
    (bcsRaw p children).driver .syncOut 1 = some (.stage p.FFTSize,4) := by
  rw [bcs_driver_eq_source p children ha .syncOut 1]
  · rfl
  · exact bcsRaw_driver_of_wire p children ⟨.stage p.FFTSize,4,.syncOut,1⟩
      (by simp [bcsRaw,biplexCoreWires])

theorem bcsRaw_driver (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false)
    (key : BiplexNode) (hk : key ∈ bcsKeys p) (j : ℕ)
    (hj : j < (bcsDepsAt p key).length) :
    (bcsRaw p children).driver key (j+1) = (bcsDepsAt p key)[j]? := by
  cases key <;> simp [bcsDepsAt] at hj
  case stage k =>
    simp [bcsKeys] at hk
    obtain ⟨i,hi,he⟩ := hk
    have hk1 : 1≤k := by omega
    have hN : k≤p.FFTSize := by omega
    have hj5 : j<5 := by
      by_cases h : k=1 <;> simpa [bcsDepsAt,h] using hj
    have hq : 1≤j+1 ∧ j+1≤5 := by omega
    rw [bcsRaw_driver_stage p children ha k (j+1) hk1 hN hq]
    by_cases hfirst : k=1
    · interval_cases j <;> simp [bcsSource,bcsDepsAt,hfirst]
    · interval_cases j <;> simp [bcsSource,bcsDepsAt,hfirst]
  case out1 =>
    have hj0 : j=0 := by simpa [bcsDepsAt] using hj
    subst j
    simpa [bcsDepsAt] using bcsRaw_driver_out1 p children ha
  case out2 =>
    have hj0 : j=0 := by simpa [bcsDepsAt] using hj
    subst j
    simpa [bcsDepsAt] using bcsRaw_driver_out2 p children ha
  case ofOut =>
    have hj0 : j=0 := by simpa [bcsDepsAt] using hj
    subst j
    simpa [bcsDepsAt] using bcsRaw_driver_ofOut p children ha
  case syncOut =>
    have hj0 : j=0 := by simpa [bcsDepsAt] using hj
    subst j
    simpa [bcsDepsAt] using bcsRaw_driver_syncOut p children ha

theorem bcsKeys_stage_mem (p : BiplexCoreP) (k : ℕ)
    (hk : 1≤k) (hN : k≤p.FFTSize) :
    BiplexNode.stage k ∈ bcsKeys p := by
  simp [bcsKeys]
  exact ⟨k-1,by omega,by omega⟩

theorem bcsDepsAt_mem (p : BiplexCoreP) (hf : 1≤p.FFTSize)
    (key : BiplexNode) (hk : key ∈ bcsKeys p)
    (v : BiplexNode × ℕ) (hv : v ∈ bcsDepsAt p key) :
    v.1 ∈ bcsKeys p := by
  cases key <;> simp [bcsDepsAt] at hv
  case stage k =>
    simp [bcsKeys] at hk
    obtain ⟨i,hi,he⟩ := hk
    by_cases hfirst : k=1
    · simp [hfirst] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [bcsKeys]
    · simp [hfirst] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact bcsKeys_stage_mem p (k-1) (by omega) (by omega)
        | simp [bcsKeys]
  case out1 =>
    rcases hv with rfl
    exact bcsKeys_stage_mem p p.FFTSize hf (le_refl _)
  case out2 =>
    rcases hv with rfl
    exact bcsKeys_stage_mem p p.FFTSize hf (le_refl _)
  case ofOut =>
    rcases hv with rfl
    exact bcsKeys_stage_mem p p.FFTSize hf (le_refl _)
  case syncOut =>
    rcases hv with rfl
    exact bcsKeys_stage_mem p p.FFTSize hf (le_refl _)

theorem bcsRaw_runPrim (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (key : BiplexNode)
    (hk : key ∈ bcsKeys p) :
    runPrim (bcsRaw p children) (bcsIndex p key) = bcsPrim p children key := by
  simp [runPrim,bcsRaw_get p children key hk]

theorem bcsRaw_runDrivers (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false)
    (hf : 1≤p.FFTSize) (key : BiplexNode)
    (hk : key ∈ bcsKeys p) :
    (runDrivers (bcsRaw p children))[bcsIndex p key]? =
      some ((bcsDepsAt p key).toArray.map fun v => some (bcsIndex p v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,
    bcsRaw_get p children key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [bcsDepsAt_length p children key hk]
  · intro j hj hj'
    have hjd : j<(bcsDepsAt p key).length := by simpa using hj'
    have hmem := bcsDepsAt_mem p hf key hk (bcsDepsAt p key)[j]
      (List.getElem_mem hjd)
    have hfind : (bcsRaw p children).blocks.findIdx?
        (·.1=(bcsDepsAt p key)[j].1) =
        some (bcsIndex p (bcsDepsAt p key)[j].1) := by
      simpa using bcsRaw_find p children _ hmem
    simp [bcsRaw_driver p children ha key hk j hjd,
      List.getElem?_eq_getElem hjd,hfind]

theorem bcsDepsAt_index_lt (p : BiplexCoreP)
    (key : BiplexNode) (hk : key ∈ bcsKeys p)
    (v : BiplexNode × ℕ) (hv : v ∈ bcsDepsAt p key) :
    bcsIndex p v.1 < bcsIndex p key := by
  cases key <;> simp [bcsDepsAt,bcsIndex] at hv ⊢
  case stage k =>
    simp [bcsKeys] at hk
    obtain ⟨i,hi,he⟩ := hk
    by_cases hfirst : k=1
    · simp [hfirst] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        simp [hfirst]
    · simp [hfirst] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        simp <;> omega
  all_goals
    rcases hv with rfl
    simp


end Casper.Blocks
