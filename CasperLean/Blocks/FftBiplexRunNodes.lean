/- Indexed source block identities for the variable-size fft_biplex runner. -/
import CasperLean.Blocks.FftBiplexRunStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The physical block sequence for the source's data ports. -/
def fbrLaneKeys (p : FftBiplexP) (s : ℕ) : List FftBiplexV :=
  (List.range (2*p.nInputs)).flatMap fun n => [.dataIn s n,.dataOut s n]

def fbrKeys (p : FftBiplexP) : List FftBiplexV :=
  [.evenBus,.oddBus,.evenSplit,.oddSplit,.sync,.shift,.syncOut,.overflow] ++
    (if p.async then [.en,.valid] else []) ++
    (List.range p.nStreams).flatMap (fbrLaneKeys p) ++ [.core,.unscrambler]

def fbrPrim (p : FftBiplexP) : FftBiplexV → Prim
  | .evenBus | .oddBus => fftBiplexBus p
  | .evenSplit | .oddSplit => fftBiplexSplit p
  | .sync => .inport 1 | .shift => .inport 2 | .syncOut => .outport 1
  | .overflow => .outport (2+2*fftBiplexBusNum p)
  | .en => .inport (3+2*fftBiplexBusNum p)
  | .valid => .outport (3+2*fftBiplexBusNum p)
  | .dataIn s n => .inport (fbrDataPort p s n)
  | .dataOut s n => .outport (2+s*(2*p.nInputs)+n)
  | .core => fftBiplexCorePrim p | .unscrambler => fftBiplexUnscramblerPrim p

def fbrPrefix (p : FftBiplexP) : ℕ := if p.async then 10 else 8

def fbrIndex (p : FftBiplexP) : FftBiplexV → ℕ
  | .evenBus => 0 | .oddBus => 1 | .evenSplit => 2 | .oddSplit => 3
  | .sync => 4 | .shift => 5 | .syncOut => 6 | .overflow => 7
  | .en => 8 | .valid => 9
  | .dataIn s n => fbrPrefix p+2*(s*(2*p.nInputs)+n)
  | .dataOut s n => fbrPrefix p+2*(s*(2*p.nInputs)+n)+1
  | .core => fbrPrefix p+4*fftBiplexBusNum p
  | .unscrambler => fbrPrefix p+4*fftBiplexBusNum p+1

private def fbrPrefixLen {α : Type} (f : ℕ → List α) (n : ℕ) : ℕ :=
  ((List.range n).flatMap f).length
private theorem fbrPrefixLen_succ {α : Type} (f : ℕ → List α) (n : ℕ) :
    fbrPrefixLen f (n+1) = fbrPrefixLen f n + (f n).length := by
  simp [fbrPrefixLen,List.range_succ,List.flatMap_append]
private theorem fbrPrefixLen_mono {α : Type} (f : ℕ → List α) :
    Monotone (fbrPrefixLen f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [fbrPrefixLen_succ]
  omega
private theorem fbrFlat_get {α : Type} (f : ℕ → List α) (n q j : ℕ)
    (hq : q < n) (hj : j < (f q).length) :
    ((List.range n).flatMap f)[fbrPrefixLen f q+j]? = (f q)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    by_cases hqn : q<n
    · rw [List.getElem?_append_left (by
        have hp := fbrPrefixLen_mono f (show q+1 ≤ n by omega)
        rw [fbrPrefixLen_succ] at hp
        change fbrPrefixLen f q + j < fbrPrefixLen f n
        omega)]
      exact ih hqn
    · have heq : q=n := by omega
      subst q
      rw [List.getElem?_append_right (by change fbrPrefixLen f n ≤ _; omega)]
      change (f n)[fbrPrefixLen f n+j - fbrPrefixLen f n]? = _
      simp

private theorem fbrPrefixLen_constant {α : Type} (f : ℕ → List α) (w n : ℕ)
    (h : ∀ q, (f q).length=w) : fbrPrefixLen f n=n*w := by
  induction n with
  | zero => simp [fbrPrefixLen]
  | succ n ih => rw [fbrPrefixLen_succ,ih,h]; simp [Nat.succ_mul]

@[simp] theorem fbrLaneKeys_length (p : FftBiplexP) (s : ℕ) :
    (fbrLaneKeys p s).length=4*p.nInputs := by
  change fbrPrefixLen (fun n => [FftBiplexV.dataIn s n,FftBiplexV.dataOut s n]) (2*p.nInputs)=_
  rw [fbrPrefixLen_constant _ 2 _ (by simp)]
  omega

theorem fbrLaneKeys_get (p : FftBiplexP) (s n j : ℕ)
    (hn : n<2*p.nInputs) (hj : j<2) :
    (fbrLaneKeys p s)[2*n+j]? = ([.dataIn s n,.dataOut s n] : List FftBiplexV)[j]? := by
  have h := fbrFlat_get (fun n => [FftBiplexV.dataIn s n,FftBiplexV.dataOut s n]) (2*p.nInputs) n j hn (by simp; omega)
  rw [fbrPrefixLen_constant _ 2 _ (by simp)] at h
  simpa [fbrLaneKeys,Nat.mul_comm] using h

theorem fbrRaw_blocks (p : FftBiplexP) :
    (fftBiplexRaw p).blocks=(fbrKeys p).map fun k => (k,fbrPrim p k) := by
  cases hp : p.async <;>
    simp [fftBiplexRaw,fbrKeys,fbrLaneKeys,fftBiplexDataNodes,fbrPrim,fbrDataPort,
      hp,List.map_flatMap]

@[simp] theorem fbrKeys_length (p : FftBiplexP) :
    (fbrKeys p).length=fbrPrefix p+4*fftBiplexBusNum p+2 := by
  have h := fbrPrefixLen_constant (fbrLaneKeys p) (4*p.nInputs) p.nStreams
    (fbrLaneKeys_length p)
  have hflat : ((List.range p.nStreams).flatMap (fbrLaneKeys p)).length =
      p.nStreams*(4*p.nInputs) := h
  cases hp : p.async <;>
    simp [fbrKeys,fbrPrefix,hp,hflat,fftBiplexBusNum] <;> ring

theorem fbrLaneKeys_mem (p : FftBiplexP) (s : ℕ) (v : FftBiplexV) :
    v ∈ fbrLaneKeys p s ↔ ∃ n<2*p.nInputs, v=.dataIn s n ∨ v=.dataOut s n := by
  simp [fbrLaneKeys,List.mem_flatMap]

private theorem fbrLaneKeys_nodup (p : FftBiplexP) (s : ℕ) :
    (fbrLaneKeys p s).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro n hn
    simp
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj hij
    apply List.disjoint_left.mpr
    intro v hvi hvj
    simp only [List.mem_cons] at hvi hvj
    rcases hvi with hi' | hi' <;> rcases hvj with hj' | hj' <;> simp_all

private theorem fbrDataKeys_nodup (p : FftBiplexP) :
    ((List.range p.nStreams).flatMap (fbrLaneKeys p)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro s hs
    exact fbrLaneKeys_nodup p s
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro s t hs ht hne
    apply List.disjoint_left.mpr
    intro v hvs hvt
    rcases (fbrLaneKeys_mem p s v).mp hvs with ⟨i,hi,hvi | hvi⟩ <;>
      rcases (fbrLaneKeys_mem p t v).mp hvt with ⟨j,hj,hvj | hvj⟩ <;> simp_all

theorem fbrKeys_nodup (p : FftBiplexP) : (fbrKeys p).Nodup := by
  have h := fbrDataKeys_nodup p
  cases hp : p.async <;>
    simp [fbrKeys,hp,List.nodup_append,h,List.mem_flatMap,fbrLaneKeys_mem]
  all_goals intro a s hs n hn hv; rcases hv with rfl | rfl <;> simp

theorem fbrDataKeys_get (p : FftBiplexP) (s n j : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) (hj : j<2) :
    ((List.range p.nStreams).flatMap (fbrLaneKeys p))[4*p.nInputs*s+2*n+j]? =
        ([.dataIn s n,.dataOut s n] : List FftBiplexV)[j]? := by
  have h := fbrFlat_get (fbrLaneKeys p) p.nStreams s (2*n+j) hs
    (by rw [fbrLaneKeys_length]; omega)
  rw [fbrPrefixLen_constant (fbrLaneKeys p) (4*p.nInputs) s (fbrLaneKeys_length p)] at h
  have hindex : s*(4*p.nInputs)+(2*n+j)=4*p.nInputs*s+2*n+j := by ring
  rw [hindex] at h
  rw [h,fbrLaneKeys_get p s n j hn hj]

theorem fbrKeys_get_data (p : FftBiplexP) (s n j : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) (hj : j<2) :
    (fbrKeys p)[fbrPrefix p+2*(s*(2*p.nInputs)+n)+j]? =
      ([.dataIn s n,.dataOut s n] : List FftBiplexV)[j]? := by
  let k := 4*p.nInputs*s+2*n+j
  have hk : k<((List.range p.nStreams).flatMap (fbrLaneKeys p)).length := by
    change k<fbrPrefixLen (fbrLaneKeys p) p.nStreams
    rw [fbrPrefixLen_constant (fbrLaneKeys p) (4*p.nInputs) p.nStreams (fbrLaneKeys_length p)]
    have hm := Nat.mul_le_mul_right (4*p.nInputs) (show s+1≤p.nStreams by omega)
    dsimp [k] at *
    nlinarith
  have hget := fbrDataKeys_get p s n j hs hn hj
  have he : fbrPrefix p+2*(s*(2*p.nInputs)+n)+j = k+fbrPrefix p := by dsimp [k]; ring
  rw [he]
  cases hp : p.async <;>
    simp only [fbrKeys,fbrPrefix,hp,Bool.false_eq_true,↓reduceIte,List.nil_append,
      List.cons_append,List.getElem?_cons_succ] <;>
    rw [List.getElem?_append_left hk] <;> exact hget

theorem fbrKeys_get_end (p : FftBiplexP) (j : ℕ) (hj : j<2) :
    (fbrKeys p)[fbrPrefix p+4*fftBiplexBusNum p+j]? =
      ([.core,.unscrambler] : List FftBiplexV)[j]? := by
  have h := fbrPrefixLen_constant (fbrLaneKeys p) (4*p.nInputs) p.nStreams
    (fbrLaneKeys_length p)
  have hlen : ((List.range p.nStreams).flatMap (fbrLaneKeys p)).length =
      4*fftBiplexBusNum p := by
    change fbrPrefixLen (fbrLaneKeys p) p.nStreams = _
    rw [h]
    simp [fftBiplexBusNum]
    ring
  have he : fbrPrefix p+4*fftBiplexBusNum p+j =
      (4*fftBiplexBusNum p+j)+fbrPrefix p := by omega
  rw [he]
  cases hp : p.async <;>
    simp only [fbrKeys,fbrPrefix,hp,Bool.false_eq_true,↓reduceIte,List.nil_append,
      List.cons_append,List.getElem?_cons_succ] <;>
    rw [List.getElem?_append_right (by rw [hlen]; omega),hlen] <;>
    simp

theorem fbrKeys_index (p : FftBiplexP) (key : FftBiplexV)
    (hk : key∈fbrKeys p) : (fbrKeys p)[fbrIndex p key]?=some key := by
  cases key with
  | dataIn s n =>
    have hb : s<p.nStreams ∧ n<2*p.nInputs := by
      simpa [fbrKeys,List.mem_flatMap,fbrLaneKeys_mem] using hk
    simpa [fbrIndex] using fbrKeys_get_data p s n 0 hb.1 hb.2 (by omega)
  | dataOut s n =>
    have hb : s<p.nStreams ∧ n<2*p.nInputs := by
      simpa [fbrKeys,List.mem_flatMap,fbrLaneKeys_mem] using hk
    simpa [fbrIndex] using fbrKeys_get_data p s n 1 hb.1 hb.2 (by omega)
  | core => simpa [fbrIndex] using fbrKeys_get_end p 0 (by omega)
  | unscrambler => simpa [fbrIndex] using fbrKeys_get_end p 1 (by omega)
  | en | valid =>
    cases hp : p.async <;> simp [fbrKeys,fbrLaneKeys_mem,List.mem_flatMap,hp] at hk
    all_goals simp [fbrKeys,fbrIndex,hp]
  | _ => cases hp : p.async <;> simp [fbrKeys,fbrIndex,hp]

theorem fbrKeys_at (p : FftBiplexP) (i : ℕ) (hi : i<(fbrKeys p).length) :
    ((fbrKeys p)[i]?).map (fbrIndex p)=some i := by
  let key := (fbrKeys p)[i]'hi
  have hk : key∈fbrKeys p := List.getElem_mem hi
  have hget : (fbrKeys p)[fbrIndex p key]?=some key := fbrKeys_index p key hk
  have he : (fbrKeys p)[fbrIndex p key]?=(fbrKeys p)[i]? := by
    simpa [key,List.getElem?_eq_getElem hi] using hget
  have hidx : fbrIndex p key=i := ((fbrKeys_nodup p).getElem?_inj hi).mp he.symm |>.symm
  simpa [key,List.getElem?_eq_getElem hi] using congrArg some hidx

theorem fbrPrim_at (p : FftBiplexP) (key : FftBiplexV)
    (hk : key∈fbrKeys p) :
    runPrim (fftBiplexRaw p) (fbrIndex p key)=fbrPrim p key := by
  simp [runPrim,fbrRaw_blocks,fbrKeys_index p key hk]

theorem fbrValues_size (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) :
    (fbrValues p ins T).size=(fftBiplexRaw p).blocks.length := by
  simp [fbrValues]

theorem fbrValues_get (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (key : FftBiplexV) (hk : key∈fbrKeys p) :
    (fbrValues p ins T)[fbrIndex p key]?=some (fbrValue p ins T key) := by
  simp [fbrValues,fbrRaw_blocks,fbrKeys_index p key hk]

theorem fbrFind (p : FftBiplexP) (key : FftBiplexV) (hk : key∈fbrKeys p) :
    (fftBiplexRaw p).blocks.toArray.findIdx? (fun b => b.1=key)=some (fbrIndex p key) := by
  have hkey := fbrKeys_index p key hk
  have hi : fbrIndex p key<(fbrKeys p).length := (List.getElem?_eq_some_iff.mp hkey).1
  have hki : (fbrKeys p)[fbrIndex p key]=key := (List.getElem?_eq_some_iff.mp hkey).2
  have hfind : (fbrKeys p).toArray.findIdx? (·=key)=some (fbrIndex p key) := by
    apply Array.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨by simpa using hi, ?_, ?_⟩
    · simpa [List.getElem_toArray] using hki
    · intro j hj he
      have hj' : j<(fbrKeys p).length := by omega
      have he' : (fbrKeys p)[j]=(fbrKeys p)[fbrIndex p key] := by
        simpa [List.getElem_toArray,hki] using he
      have := (fbrKeys_nodup p).getElem_inj_iff.mp he'
      omega
  simpa [fbrRaw_blocks,List.map_toArray,Array.findIdx?_map,Function.comp_def] using hfind

end Casper.Blocks
