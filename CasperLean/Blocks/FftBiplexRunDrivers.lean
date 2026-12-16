/- Actual indexed dependencies and driver rows of fft_biplex. -/
import CasperLean.Blocks.FftBiplexRunNodes

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Input wires of each generated block, in physical port order. -/
def fbrDeps (p : FftBiplexP) : FftBiplexV → List (FftBiplexV × ℕ)
  | .evenBus | .oddBus => [] -- expanded below by the equations for the two buses
  | .evenSplit => [(.unscrambler,1)] | .oddSplit => [(.unscrambler,2)]
  | .sync | .shift | .en | .dataIn .. => []
  | .syncOut => [(.unscrambler,3)] | .overflow => [(.core,4)]
  | .valid => [(.unscrambler,4)]
  | .dataOut s n =>
      let k := s*(2*p.nInputs)+n
      [(if k%2=0 then .evenSplit else .oddSplit,k/2+1)]
  | .core => [(.sync,1),(.shift,1),(.evenBus,1),(.oddBus,1)] ++
      if p.async then [(.en,1)] else []
  | .unscrambler => [(.core,2),(.core,3),(.core,1)] ++
      if p.async then [(.core,5)] else []

/-- Source bus inputs use quotient/remainder to recover stream and lane. -/
def fbrBusDeps (p : FftBiplexP) (odd : Bool) : List (FftBiplexV × ℕ) :=
  (List.range (fftBiplexBusNum p)).map fun j =>
    let v := fbrBusSource p j odd
    (.dataIn v.1 v.2,1)

def fbrInputs (p : FftBiplexP) (key : FftBiplexV) : List (FftBiplexV × ℕ) :=
  match key with
  | .evenBus => fbrBusDeps p false
  | .oddBus => fbrBusDeps p true
  | _ => fbrDeps p key

theorem fbrInputs_length (p : FftBiplexP) (key : FftBiplexV) :
    (fbrInputs p key).length=(fbrPrim p key).arity := by
  cases hp : p.async <;> cases key <;>
    simp [fbrInputs,fbrDeps,fbrBusDeps,fbrPrim,fftBiplexBus,fftBiplexSplit,
      fftBiplexCorePrim,fftBiplexUnscramblerPrim,Prim.arity,hp]

theorem fbrBusSource_bounds (p : FftBiplexP) (j : ℕ) (odd : Bool)
    (hj : j<fftBiplexBusNum p) :
    (fbrBusSource p j odd).1<p.nStreams ∧ (fbrBusSource p j odd).2<2*p.nInputs := by
  have hn : 0<p.nInputs := by
    by_contra h
    have : p.nInputs=0 := by omega
    simp [fftBiplexBusNum,this] at hj
  have hs : j/p.nInputs<p.nStreams := by
    apply (Nat.div_lt_iff_lt_mul hn).2
    simpa [fftBiplexBusNum,Nat.mul_comm] using hj
  have hr := Nat.mod_lt j hn
  cases odd <;> simp [fbrBusSource,hs] <;> omega

theorem fbrKeys_dataIn_mem (p : FftBiplexP) (s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) : .dataIn s n∈fbrKeys p := by
  simp [fbrKeys,List.mem_flatMap,fbrLaneKeys_mem,hs,hn]

theorem fbrBusDeps_mem (p : FftBiplexP) (odd : Bool) (d : FftBiplexV × ℕ)
    (hd : d∈fbrBusDeps p odd) : d.1∈fbrKeys p := by
  simp only [fbrBusDeps,List.mem_map] at hd
  obtain ⟨j,hj,he⟩ := hd
  have hb := fbrBusSource_bounds p j odd (List.mem_range.mp hj)
  rw [←he]
  exact fbrKeys_dataIn_mem p _ _ hb.1 hb.2

theorem fbrInputs_mem (p : FftBiplexP) (key : FftBiplexV)
    (hk : key∈fbrKeys p) (d : FftBiplexV × ℕ) (hd : d∈fbrInputs p key) :
    d.1∈fbrKeys p := by
  cases hp : p.async <;> cases key <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hk
  all_goals simp only [fbrInputs,fbrDeps,hp,Bool.false_eq_true,↓reduceIte,
    List.append_nil,List.mem_cons] at hd
  all_goals try solve | simp at hd
  all_goals try solve | exact fbrBusDeps_mem p _ d hd
  all_goals try simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hd ⊢
  all_goals try solve | aesop

/-- The source's flat bus position uniquely determines its stream and lane. -/
theorem fbrBus_coords (p : FftBiplexP) (s n j : ℕ) (odd : Bool)
    (hn : n<2*p.nInputs)
    (hpar : (if n%2=0 then FftBiplexV.evenBus else .oddBus) =
      (if odd then .oddBus else .evenBus))
    (hslot : (s*(2*p.nInputs)+n)/2=j) :
    (s,n)=fbrBusSource p j odd := by
  have hni : 0<p.nInputs := by omega
  have hd : (s*(2*p.nInputs)+n)/2=s*p.nInputs+n/2 := by
    have he : s*(2*p.nInputs)+n=2*(s*p.nInputs)+n := by ring
    rw [he,Nat.mul_add_div (by omega)]
  have hrem : n/2<p.nInputs := by omega
  have hj : j=p.nInputs*s+n/2 := by rw [hd] at hslot; nlinarith
  have hdiv : j/p.nInputs=s := by
    rw [hj,Nat.mul_add_div hni,Nat.div_eq_of_lt hrem]
    simp
  have hmod : j%p.nInputs=n/2 := by
    rw [hj,Nat.mul_add_mod,Nat.mod_eq_of_lt hrem]
  have hpar' : n%2=(if odd then 1 else 0) := by
    cases odd <;> simp at hpar ⊢ <;> omega
  simp only [fbrBusSource,hdiv,hmod,Prod.mk.injEq,true_and]
  omega

theorem fbr_driver_bus (p : FftBiplexP) (odd : Bool) (j : ℕ)
    (hj : j<fftBiplexBusNum p) :
    (fftBiplexRaw p).driver (if odd then .oddBus else .evenBus) (j+1)=
      some (.dataIn (fbrBusSource p j odd).1 (fbrBusSource p j odd).2,1) := by
  have hni : 0<p.nInputs := by
    by_contra h
    have : p.nInputs=0 := by omega
    simp [fftBiplexBusNum,this] at hj
  let s := (fbrBusSource p j odd).1
  let n := (fbrBusSource p j odd).2
  have hb := fbrBusSource_bounds p j odd hj
  have hr := Nat.mod_lt j hni
  have hsum : s*p.nInputs+j%p.nInputs=j := by
    have hm := Nat.mod_add_div j p.nInputs
    simpa [s,fbrBusSource,Nat.add_comm,Nat.mul_comm] using hm
  have hindex : (s*(2*p.nInputs)+n)/2=j := by
    have he : s*(2*p.nInputs)+n=2*j+(if odd then 1 else 0) := by
      rw [←hsum]
      simp only [n,fbrBusSource]
      ring
    rw [he]
    cases odd with
    | false => simp
    | true => simp only [↓reduceIte]; omega
  have hpar : (if n%2=0 then FftBiplexV.evenBus else .oddBus)=
      (if odd then .oddBus else .evenBus) := by
    cases odd <;> simp [n,fbrBusSource,Nat.add_mod]
  apply Netlist.driver_of_unique
  · have hw := fftBiplex_data_input_wire p s n hb.1 hb.2
    simpa [s,n,hpar,hindex] using hw
  · intro w hw hd hp
    simp [fftBiplexRaw,fftBiplexDataWires,List.mem_flatMap] at hw
    rcases hw with ⟨s',hs',n',hn',hw | hw⟩ | hw
    · subst w
      dsimp only at hd hp
      have hs : (s',n')=fbrBusSource p j odd :=
        fbrBus_coords p s' n' j odd hn' hd (by omega)
      cases hs
      rfl
    · subst w
      cases odd <;> simp at hd
    · cases odd <;> simp_all <;> aesop

theorem fbr_driver_dataOut (p : FftBiplexP) (s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (fftBiplexRaw p).driver (.dataOut s n) 1 =
      some ((if (s*(2*p.nInputs)+n)%2=0 then .evenSplit else .oddSplit),
        (s*(2*p.nInputs)+n)/2+1) := by
  apply Netlist.driver_of_unique
  · exact fftBiplex_data_output_wire p s n hs hn
  · intro w hw hd hp
    simp [fftBiplexRaw,fftBiplexDataWires,List.mem_flatMap] at hw
    rcases hw with ⟨s',hs',n',hn',hw | hw⟩ | hw
    · subst w
      dsimp only at hd
      split_ifs at hd
    · subst w
      dsimp only at hd
      cases hd
      rfl
    · simp_all; aesop

theorem fbrDataWires_find_none (p : FftBiplexP) (key : FftBiplexV) (port : ℕ)
    (h0 : key≠.evenBus) (h1 : key≠.oddBus)
    (h2 : ∀ s n, key≠.dataOut s n) :
    (fftBiplexDataWires p).find? (fun w => decide (w.dst=key) && decide (w.dp=port))=none := by
  apply List.find?_eq_none.mpr
  intro w hw
  simp [fftBiplexDataWires,List.mem_flatMap] at hw
  obtain ⟨s,hs,n,hn,hw | hw⟩ := hw
  · subst w
    have he : FftBiplexV.evenBus≠key := Ne.symm h0
    have ho : FftBiplexV.oddBus≠key := Ne.symm h1
    split_ifs <;> simp_all
  · subst w
    have he : FftBiplexV.dataOut s n≠key := Ne.symm (h2 s n)
    simp [he]

theorem fbr_driver_input (p : FftBiplexP) (key : FftBiplexV) (j : ℕ)
    (hk : key∈fbrKeys p) (hj : j<(fbrInputs p key).length) :
    (fftBiplexRaw p).driver key (j+1)=(fbrInputs p key)[j]? := by
  cases key with
  | evenBus =>
    have hj' : j<fftBiplexBusNum p := by simpa [fbrInputs,fbrBusDeps] using hj
    simpa [fbrInputs,fbrBusDeps,hj'] using fbr_driver_bus p false j hj'
  | oddBus =>
    have hj' : j<fftBiplexBusNum p := by simpa [fbrInputs,fbrBusDeps] using hj
    simpa [fbrInputs,fbrBusDeps,hj'] using fbr_driver_bus p true j hj'
  | dataOut s n =>
    have hb : s<p.nStreams ∧ n<2*p.nInputs := by
      simpa [fbrKeys,List.mem_flatMap,fbrLaneKeys_mem] using hk
    have hj0 : j=0 := by simpa [fbrInputs,fbrDeps] using hj
    subst j
    simpa [fbrInputs,fbrDeps] using fbr_driver_dataOut p s n hb.1 hb.2
  | _ =>
    cases hp : p.async <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hk
    all_goals simp [fbrInputs,fbrDeps,hp] at hj
    all_goals have hj5 : j<5 := by omega
    all_goals interval_cases j
    all_goals simp_all [fbrInputs,fbrDeps,Netlist.driver,fftBiplexRaw,
      fbrDataWires_find_none,List.find?_append]

private theorem fbrRange_get (xs : List (FftBiplexV × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.sync,1))=xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

/-- Each compiled physical driver row is the source wire list with its real
block index and physical output port. -/
theorem fbrDrivers_row (p : FftBiplexP) (key : FftBiplexV) (hk : key∈fbrKeys p) :
    (runDrivers (fftBiplexRaw p))[fbrIndex p key]?=
      some ((fbrInputs p key).toArray.map fun v => some (fbrIndex p v.1,v.2)) := by
  let xs := fbrInputs p key
  have hmap : ((List.range xs.length).map (fun j => do
      let (s,q) ← (fftBiplexRaw p).driver key (j+1)
      let k ← (fftBiplexRaw p).blocks.toArray.findIdx? (fun b => b.1=s)
      pure (k,q))).toArray =
      (xs.toArray.map fun v => some (fbrIndex p v.1,v.2)) := by
    have hlist : (List.range xs.length).map (fun j => do
        let (s,q) ← (fftBiplexRaw p).driver key (j+1)
        let k ← (fftBiplexRaw p).blocks.toArray.findIdx? (fun b => b.1=s)
        pure (k,q)) = xs.map (fun v => some (fbrIndex p v.1,v.2)) := by
      conv_rhs => rw [←fbrRange_get xs]
      simp only [List.map_map]
      apply List.map_congr_left
      intro j hj
      have hj' : j<xs.length := List.mem_range.mp hj
      let d := xs.getD j (.sync,1)
      have hget : xs[j]?=some d := by simp [d,List.getElem?_eq_getElem hj']
      have hmem : d∈xs := by
        simp [d,List.getElem?_eq_getElem hj']
      have hf := fbrFind p d.1 (fbrInputs_mem p key hk d hmem)
      have hd := fbr_driver_input p key j hk hj'
      change (fftBiplexRaw p).driver key (j+1)=xs[j]? at hd
      rw [hget] at hd
      change (do
        let (s,q) ← (fftBiplexRaw p).driver key (j+1)
        let k ← (fftBiplexRaw p).blocks.toArray.findIdx? (fun b => b.1=s)
        pure (k,q)) = some (fbrIndex p d.1,d.2)
      rw [hd]
      change (do
        let k ← (fftBiplexRaw p).blocks.toArray.findIdx? (fun b => b.1=d.1)
        pure (k,d.2)) = some (fbrIndex p d.1,d.2)
      rw [hf]
      rfl
    simpa only [List.map_toArray] using congrArg List.toArray hlist
  have hget : (fftBiplexRaw p).blocks.toArray[fbrIndex p key]?=some (key,fbrPrim p key) := by
    simp [fbrRaw_blocks,fbrKeys_index p key hk]
  unfold runDrivers
  rw [Array.getElem?_map,hget]
  simp only [Option.map_some]
  rw [←fbrInputs_length p key]
  simpa only using congrArg some hmap

end Casper.Blocks
