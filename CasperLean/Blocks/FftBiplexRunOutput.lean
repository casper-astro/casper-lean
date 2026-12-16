/- Original physical output ports of the arbitrary-stream wrapper. -/
import CasperLean.Blocks.FftBiplexRunCollect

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

private theorem fbrCollect_value (p : FftBiplexP) (ins : Array FbrStream) (T q : ℕ)
    (key : FftBiplexV) (hk : key∈fbrKeys p)
    (hout : fbrPrim p key=.outport (q+1))
    (hu : ∀ v∈fbrKeys p, fbrPrim p v=.outport (q+1) → v=key) :
    (runCollect (fftBiplexRaw p) T ((fbrValues p ins T).map some))[q]?=
      some (fbrAt (fbrValue p ins T key) T 0) := by
  rw [fbrCollect_node p T q _ key hk hout hu]
  simp [fbrValues_get p ins T key hk,fbrAt,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?]

/-- Exact source sync port, including arbitrary absent or changing-type inputs. -/
theorem fftBiplexRaw_run_sync (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) :
    ((fftBiplexRaw p).run ins T)[0]?=some (fbrAt (fbrUnscrambler p ins T) T 2) := by
  have hk : FftBiplexV.syncOut∈fbrKeys p := by simp [fbrKeys]
  rw [fftBiplexRaw_run p ins T hb,
    fbrCollect_value p ins T 0 .syncOut hk (by rfl) (fbrUnique_sync p)]
  simp [fbrValue,fbrPort,runBlockStreams,fbrAt]

/-- Exact source overflow port, before any numerical reinterpretation. -/
theorem fftBiplexRaw_run_overflow (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) :
    ((fftBiplexRaw p).run ins T)[1+2*fftBiplexBusNum p]?=
      some (fbrAt (fbrCore p ins T) T 3) := by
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
  rw [fftBiplexRaw_run p ins T hb,
    fbrCollect_value p ins T (1+2*fftBiplexBusNum p) .overflow hk hout hu]
  simp [fbrValue,fbrPort,runBlockStreams,fbrAt]

/-- The asynchronous source valid port is the true unscrambler output. -/
theorem fftBiplexRaw_run_valid (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) (ha : p.async=true) :
    ((fftBiplexRaw p).run ins T)[2+2*fftBiplexBusNum p]?=
      some (fbrAt (fbrUnscrambler p ins T) T 3) := by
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
  rw [fftBiplexRaw_run p ins T hb,
    fbrCollect_value p ins T (2+2*fftBiplexBusNum p) .valid hk hout hu]
  simp [fbrValue,fbrPort,runBlockStreams,fbrAt]

/-- Every physical data port selects its source split lane in original order. -/
theorem fftBiplexRaw_run_data (p : FftBiplexP) (ins : Array FbrStream) (T s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    ((fftBiplexRaw p).run ins T)[1+s*(2*p.nInputs)+n]?=
      some (fbrAt (fbrSplit p ins T ((s*(2*p.nInputs)+n)%2≠0)) T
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
  rw [fftBiplexRaw_run p ins T hb,
    fbrCollect_value p ins T (1+s*(2*p.nInputs)+n) (.dataOut s n) hk hout hu]
  simp [fbrValue,fbrPort,runBlockStreams,fbrAt]

/-- Source checks and successful actual child initializers for a nonempty
wrapper. The collision guard records the source's concatenated block names. -/
structure FftBiplexRunDomain (p : FftBiplexP) : Prop where
  fft_pos : 0<p.FFTSize
  inputs_pos : 0<p.nInputs
  streams_pos : 0<p.nStreams
  names_unique : fftBiplexDataNamesUnique p=true
  core_ok : ∃ core, biplexCore (fftBiplexCoreParams p)=.ok core
  unscr_ok : ∃ unscr, biplexCplxUnscrambler (fftBiplexUnscramblerParams p)=.ok unscr

/-- The actual source generator and the exact source-order run are connected. -/
theorem fftBiplex_sem_run (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    Netlist.sem fuel (fftBiplex p) ins T=(fftBiplexRaw p).run ins T := by
  obtain ⟨core,hc⟩ := d.core_ok
  obtain ⟨unscr,hu⟩ := d.unscr_ok
  rw [fftBiplex_generate_raw p d.fft_pos d.inputs_pos d.names_unique core unscr hc hu]
  rfl

theorem fftBiplex_sem_sync (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    (Netlist.sem fuel (fftBiplex p) ins T)[0]?=
      some (fbrAt (fbrUnscrambler p ins T) T 2) := by
  rw [fftBiplex_sem_run p d]
  exact fftBiplexRaw_run_sync p ins T (Nat.mul_pos d.inputs_pos d.streams_pos)

theorem fftBiplex_sem_overflow (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    (Netlist.sem fuel (fftBiplex p) ins T)[1+2*fftBiplexBusNum p]?=
      some (fbrAt (fbrCore p ins T) T 3) := by
  rw [fftBiplex_sem_run p d]
  exact fftBiplexRaw_run_overflow p ins T (Nat.mul_pos d.inputs_pos d.streams_pos)

theorem fftBiplex_sem_valid (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (ha : p.async=true) (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    (Netlist.sem fuel (fftBiplex p) ins T)[2+2*fftBiplexBusNum p]?=
      some (fbrAt (fbrUnscrambler p ins T) T 3) := by
  rw [fftBiplex_sem_run p d]
  exact fftBiplexRaw_run_valid p ins T (Nat.mul_pos d.inputs_pos d.streams_pos) ha

theorem fftBiplex_sem_data (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (Netlist.sem fuel (fftBiplex p) ins T)[1+s*(2*p.nInputs)+n]?=
      some (fbrAt (fbrSplit p ins T ((s*(2*p.nInputs)+n)%2≠0)) T
        ((s*(2*p.nInputs)+n)/2)) := by
  rw [fftBiplex_sem_run p d]
  exact fftBiplexRaw_run_data p ins T s n hs hn

def fbrOutputCount (p : FftBiplexP) : ℕ :=
  2+2*fftBiplexBusNum p+(if p.async then 1 else 0)

private def fbrOutputNum : Prim → ℕ
  | .outport k => k
  | .tap b _ _ nin _ => b+nin-1
  | _ => 0

private theorem fbrFold_bound (xs : List ℕ) (z bound : ℕ) (hz : z≤bound)
    (h : ∀ x∈xs, x≤bound) : xs.foldl max z≤bound := by
  induction xs generalizing z with
  | nil => simpa using hz
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact max_le hz (h x (by simp))
    · intro y hy
      exact h y (by simp [hy])

private theorem fbrPrim_output_bound (p : FftBiplexP) (v : FftBiplexV)
    (hv : v∈fbrKeys p) : fbrOutputNum (fbrPrim p v)≤fbrOutputCount p := by
  cases hp : p.async <;> cases v <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hv
  all_goals simp [fbrPrim,fbrOutputNum,fbrOutputCount,hp,
    fftBiplexBus,fftBiplexSplit,fftBiplexCorePrim,fftBiplexUnscramblerPrim]
  all_goals try solve | omega
  all_goals rename_i s n
  all_goals have h := fbrLinear_bound p s n hv.1 hv.2
  all_goals omega

private theorem fbrOutput_count (p : FftBiplexP) :
    (((fftBiplexRaw p).blocks.toArray.map Prod.snd).toList.map fbrOutputNum).foldl max 0 =
      fbrOutputCount p := by
  apply Nat.le_antisymm
  · simp only [Array.toList_map,List.map_map,fbrRaw_blocks]
    apply fbrFold_bound _ _ _ (by simp [fbrOutputCount])
    intro x hx
    rcases List.mem_map.mp hx with ⟨v,hv,rfl⟩
    exact fbrPrim_output_bound p v hv
  · cases ha : p.async
    · have hk : FftBiplexV.overflow∈fbrKeys p := by simp [fbrKeys]
      have hout : fbrPrim p .overflow=.outport (1+2*fftBiplexBusNum p+1) := by
        change Prim.outport (2+2*fftBiplexBusNum p)=_
        apply congrArg Prim.outport
        omega
      have h := fbrOutput_count_gt p .overflow (1+2*fftBiplexBusNum p) hk hout
      change 1+2*fftBiplexBusNum p<
        (((fftBiplexRaw p).blocks.toArray.map Prod.snd).toList.map fbrOutputNum).foldl max 0 at h
      simp only [fbrOutputCount,ha,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      omega
    · have hk : FftBiplexV.valid∈fbrKeys p := by simp [fbrKeys,ha]
      have hout : fbrPrim p .valid=.outport (2+2*fftBiplexBusNum p+1) := by
        change Prim.outport (3+2*fftBiplexBusNum p)=_
        apply congrArg Prim.outport
        omega
      have h := fbrOutput_count_gt p .valid (2+2*fftBiplexBusNum p) hk hout
      change 2+2*fftBiplexBusNum p<
        (((fftBiplexRaw p).blocks.toArray.map Prod.snd).toList.map fbrOutputNum).foldl max 0 at h
      simp only [fbrOutputCount,ha,↓reduceIte]
      omega

/-- The original collector exposes exactly the source physical port count. -/
theorem fftBiplex_sem_size (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    (Netlist.sem fuel (fftBiplex p) ins T).size=fbrOutputCount p := by
  rw [fftBiplex_sem_schedule p d.fft_pos d.inputs_pos d.streams_pos d.names_unique
    d.core_ok.choose d.unscr_ok.choose d.core_ok.choose_spec d.unscr_ok.choose_spec]
  unfold runCollect
  simp only [Array.size_map,List.size_toArray,List.length_range]
  exact fbrOutput_count p

end Casper.Blocks
