/- Original physical output ports of the arbitrary-stream wrapper. -/
import CasperLean.Blocks.FftBiplexCoreSourceCollect
import CasperLean.Blocks.FftBiplexCoreSourceClean

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fbrLinear_bound (p : FftBiplexP) (s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    s*(2*p.nInputs)+n<2*fftBiplexBusNum p := by
  have hm := Nat.mul_le_mul_right (2*p.nInputs) (show s+1≤p.nStreams by omega)
  simp only [fftBiplexBusNum]
  nlinarith

private theorem fbrLinear_inj (p : FftBiplexP) (s n t m : ℕ)
    (hn : n<2*p.nInputs) (hm : m<2*p.nInputs)
    (he : s*(2*p.nInputs)+n=t*(2*p.nInputs)+m) : s=t ∧ n=m := by
  have hw : 0<2*p.nInputs := by omega
  have hdiv (a b : ℕ) (hb : b<2*p.nInputs) :
      (a*(2*p.nInputs)+b)/(2*p.nInputs)=a := by
    rw [Nat.mul_comm a (2*p.nInputs),Nat.mul_add_div hw,Nat.div_eq_of_lt hb]
    simp
  have hs := congrArg (fun k : ℕ => k/(2*p.nInputs)) he
  rw [hdiv s n hn,hdiv t m hm] at hs
  constructor
  · exact hs
  · subst t
    omega

private theorem fbrUnique_sync (p : FftBiplexP) (v : FftBiplexV)
    (hv : v∈fbrKeys p) (he : fbrPrim p v=.outport 1) : v=.syncOut := by
  cases hp : p.async <;> cases v <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hv
  all_goals simp [fbrPrim,fftBiplexBus,fftBiplexSplit,fftBiplexCorePrim,fftBiplexUnscramblerPrim] at he
  all_goals try solve | rfl | omega

private theorem fbrUnique_overflow (p : FftBiplexP) (v : FftBiplexV)
    (hv : v∈fbrKeys p) (he : fbrPrim p v=.outport (2+2*fftBiplexBusNum p)) : v=.overflow := by
  cases hp : p.async <;> cases v <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hv
  all_goals simp [fbrPrim,fftBiplexBus,fftBiplexSplit,fftBiplexCorePrim,fftBiplexUnscramblerPrim] at he
  all_goals try solve | rfl | omega
  all_goals rename_i s' n'
  all_goals have hb := fbrLinear_bound p s' n' hv.1 hv.2
  all_goals omega

private theorem fbrUnique_valid (p : FftBiplexP) (v : FftBiplexV) (ha : p.async=true)
    (hv : v∈fbrKeys p) (he : fbrPrim p v=.outport (3+2*fftBiplexBusNum p)) : v=.valid := by
  cases v <;> simp [fbrKeys,ha,List.mem_flatMap,fbrLaneKeys_mem] at hv
  all_goals simp [fbrPrim,fftBiplexBus,fftBiplexSplit,fftBiplexCorePrim,fftBiplexUnscramblerPrim] at he
  all_goals try solve | rfl | omega
  all_goals rename_i s' n'
  all_goals have hb := fbrLinear_bound p s' n' hv.1 hv.2
  all_goals omega

private theorem fbrUnique_data (p : FftBiplexP) (s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) (v : FftBiplexV)
    (hv : v∈fbrKeys p) (he : fbrPrim p v=.outport (2+s*(2*p.nInputs)+n)) :
    v=.dataOut s n := by
  have hb := fbrLinear_bound p s n hs hn
  cases hp : p.async <;> cases v <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hv
  all_goals simp [fbrPrim,fftBiplexBus,fftBiplexSplit,fftBiplexCorePrim,fftBiplexUnscramblerPrim] at he
  all_goals try solve | omega
  all_goals rename_i s' n'
  all_goals have hi := fbrLinear_inj p s' n' s n hv.2 hn (by omega)
  all_goals obtain ⟨rfl,rfl⟩ := hi
  all_goals rfl

private theorem fbsCollect_value (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T q : ℕ)
    (key : FftBiplexV) (hk : key∈fbrKeys p)
    (hout : fbrPrim p key=.outport (q+1))
    (hu : ∀ v∈fbrKeys p, fbrPrim p v=.outport (q+1) → v=key) :
    (runCollect (fftBiplexCoreSourceRaw p core) T ((fbsValues p core ins T).map some))[q]?=
      some (fbrAt (fbsValue p core ins T key) T 0) := by
  rw [fbsCollect_eq,fbrCollect_node p T q _ key hk hout hu]
  simp [fbsValues_get p core ins T key hk,fbrAt,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?]

/-- Exact source sync port, including arbitrary absent or changing-type inputs. -/
theorem fftBiplexCoreSourceRaw_run_sync (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) :
    ((fftBiplexCoreSourceRaw p core).run ins T)[0]?=some (fbrAt (fbsUnscrambler p core ins T) T 2) := by
  have hk : FftBiplexV.syncOut∈fbrKeys p := by simp [fbrKeys]
  rw [fftBiplexCoreSourceRaw_run p core ins T hb,
    fbsCollect_value p core ins T 0 .syncOut hk (by rfl) (fbrUnique_sync p)]
  simp [fbsValue,fbrPort,runBlockStreams,fbrAt]

/-- Exact source overflow port, before any numerical reinterpretation. -/
theorem fftBiplexCoreSourceRaw_run_overflow (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) :
    ((fftBiplexCoreSourceRaw p core).run ins T)[1+2*fftBiplexBusNum p]?=
      some (fbrAt (fbsCore p core ins T) T 3) := by
  have hk : FftBiplexV.overflow∈fbrKeys p := by simp [fbrKeys]
  have hout : fbrPrim p .overflow=.outport (1+2*fftBiplexBusNum p+1) := by
    change Prim.outport (2+2*fftBiplexBusNum p)=_
    apply congrArg Prim.outport
    omega
  have hu : ∀ v∈fbrKeys p, fbrPrim p v=.outport (1+2*fftBiplexBusNum p+1) → v=.overflow := by
    intro v hv he
    apply fbrUnique_overflow p v hv
    have hnum : 1+2*fftBiplexBusNum p+1=2+2*fftBiplexBusNum p := by omega
    rw [hnum] at he
    exact he
  rw [fftBiplexCoreSourceRaw_run p core ins T hb,
    fbsCollect_value p core ins T (1+2*fftBiplexBusNum p) .overflow hk hout hu]
  simp [fbsValue,fbrPort,runBlockStreams,fbrAt]

/-- The asynchronous source valid port is the true unscrambler output. -/
theorem fftBiplexCoreSourceRaw_run_valid (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) (ha : p.async=true) :
    ((fftBiplexCoreSourceRaw p core).run ins T)[2+2*fftBiplexBusNum p]?=
      some (fbrAt (fbsUnscrambler p core ins T) T 3) := by
  have hk : FftBiplexV.valid∈fbrKeys p := by simp [fbrKeys,ha]
  have hout : fbrPrim p .valid=.outport (2+2*fftBiplexBusNum p+1) := by
    change Prim.outport (3+2*fftBiplexBusNum p)=_
    apply congrArg Prim.outport
    omega
  have hu : ∀ v∈fbrKeys p, fbrPrim p v=.outport (2+2*fftBiplexBusNum p+1) → v=.valid := by
    intro v hv he
    apply fbrUnique_valid p v ha hv
    have hnum : 2+2*fftBiplexBusNum p+1=3+2*fftBiplexBusNum p := by omega
    rw [hnum] at he
    exact he
  rw [fftBiplexCoreSourceRaw_run p core ins T hb,
    fbsCollect_value p core ins T (2+2*fftBiplexBusNum p) .valid hk hout hu]
  simp [fbsValue,fbrPort,runBlockStreams,fbrAt]

/-- Every physical data port selects its source split lane in original order. -/
theorem fftBiplexCoreSourceRaw_run_data (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    ((fftBiplexCoreSourceRaw p core).run ins T)[1+s*(2*p.nInputs)+n]?=
      some (fbrAt (fbsSplit p core ins T ((s*(2*p.nInputs)+n)%2≠0)) T
        ((s*(2*p.nInputs)+n)/2)) := by
  have hb : 0<fftBiplexBusNum p := by
    have hi : 0<p.nInputs := by omega
    have hs' : 0<p.nStreams := by omega
    exact Nat.mul_pos hi hs'
  have hk : FftBiplexV.dataOut s n∈fbrKeys p := by
    simp [fbrKeys,List.mem_flatMap,fbrLaneKeys_mem,hs,hn]
  have hout : fbrPrim p (.dataOut s n)=.outport (1+s*(2*p.nInputs)+n+1) := by
    change Prim.outport (2+s*(2*p.nInputs)+n)=_
    apply congrArg Prim.outport
    omega
  have hu : ∀ v∈fbrKeys p, fbrPrim p v=.outport (1+s*(2*p.nInputs)+n+1) → v=.dataOut s n := by
    intro v hv he
    apply fbrUnique_data p s n hs hn v hv
    have hnum : 1+s*(2*p.nInputs)+n+1=2+s*(2*p.nInputs)+n := by omega
    rw [hnum] at he
    exact he
  rw [fftBiplexCoreSourceRaw_run p core ins T hb,
    fbsCollect_value p core ins T (1+s*(2*p.nInputs)+n) (.dataOut s n) hk hout hu]
  simp [fbsValue,fbrPort,runBlockStreams,fbrAt]


end Casper.Blocks
