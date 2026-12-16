/- Physical source inputs through the actual wrapper bus creators to the core. -/
import CasperLean.Blocks.FftBiplexRunInit
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.FFT.BiplexLocalRecurrence

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Actual bus-creator inputs, in the source's quotient/remainder lane order. -/
def fbrBusInputs (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) (odd : Bool) : Array FbrStream :=
  ((List.range (fftBiplexBusNum p)).map fun j =>
    let v := fbrBusSource p j odd
    fbrAt (fbrInput ins T (fbrDataPort p v.1 v.2)) T 0).toArray

/-- Actual input array of the nested source core. -/
def fbrCoreInputs (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) : Array FbrStream :=
  ([fbrAt (fbrInput ins T 1) T 0,fbrAt (fbrInput ins T 2) T 0,
    fbrAt (fbrBus p ins T false) T 0,fbrAt (fbrBus p ins T true) T 0] ++
    if p.async then [fbrAt (fbrInput ins T (3+2*fftBiplexBusNum p)) T 0] else []).toArray

@[simp] theorem fbrInput_sample (ins : Array FbrStream) (T port t : ℕ) (ht : t≤T) :
    ((fbrAt (fbrInput ins T port) T 0)[t]?).getD none=
      (ins[port-1]?.bind (·[t]?)).getD none := by
  simp [fbrAt,fbrInput,runBlockStreams,show t<T+1 by omega]

theorem fbrBusInputs_sample (p : FftBiplexP) (ins : Array FbrStream) (T j t : ℕ)
    (odd : Bool) (hj : j<fftBiplexBusNum p) (ht : t≤T) :
    ((fbrBusInputs p ins T odd)[j]?.bind (·[t]?)).getD none=
      (ins[fbrDataPort p (fbrBusSource p j odd).1 (fbrBusSource p j odd).2-1]?.bind (·[t]?)).getD none := by
  simp [fbrBusInputs,hj,fbrInput_sample _ _ _ _ ht]

/-- The real bus-create child concatenates the present source-selected words.
Their raw bits and metadata may vary; no fit condition is assumed. -/
theorem fbrBus_value (p : FftBiplexP) (ins : Array FbrStream) (T t : ℕ)
    (odd : Bool) (hb : 0<fftBiplexBusNum p) (ht : t≤T) (v : ℕ → TV)
    (hv : ∀ j<fftBiplexBusNum p,
      (ins[fbrDataPort p (fbrBusSource p j odd).1 (fbrBusSource p j odd).2-1]?.bind (·[t]?)).getD none=some (v j)) :
    ((fbrAt (fbrBus p ins T odd) T 0)[t]?).getD none=
      some ⟨{w:=((List.range (fftBiplexBusNum p)).map fun j => (v j).ty.w).sum},
        Casper.concat ((List.range (fftBiplexBusNum p)).map fun j => ((v j).bits,(v j).ty.w))⟩ := by
  have hin : ∀ j<fftBiplexBusNum p,
      ((fbrBusInputs p ins T odd)[j]?.bind (·[t]?)).getD none=some (v j) := by
    intro j hj
    rw [fbrBusInputs_sample p ins T j t odd hj ht,hv j hj]
  have h := busCreate_sem_value (fftBiplexBusNum p) hb 64 T t
    (fbrBusInputs p ins T odd) v ht hin
  change ((fbrBus p ins T odd)[0]?.getD (Array.replicate (T+1) none))[t]?.getD none=_
  rw [run_sample_default]
  simpa [fbrBus,fftBiplexBus,fbrBusInputs,run_lib_sample] using h

/-- Packed actual input words, preserving the bus creator's no-mask behavior. -/
def fbrPacked (p : FftBiplexP) (v : Bool → ℕ → ℕ → TV) (odd : Bool) (t : ℕ) : ℕ :=
  Casper.concat ((List.range (fftBiplexBusNum p)).map fun j => ((v odd j t).bits,2*p.inputBitWidth))

/-- Physical input samples needed by the source core. Data metadata may vary;
only its width is fixed, and raw bits remain unrestricted. -/
structure FftBiplexPhysicalPrefix (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (tyShift : Ty) (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  sync : ∀ t≤T, (ins[0]?.bind (·[t]?)).getD none=some (syncTV (rst t))
  shift : ∀ t≤T, (ins[1]?.bind (·[t]?)).getD none=some ⟨tyShift,shift t⟩
  data : ∀ odd j, j<fftBiplexBusNum p → ∀ t≤T,
    (ins[fbrDataPort p (fbrBusSource p j odd).1 (fbrBusSource p j odd).2-1]?.bind (·[t]?)).getD none=
      some (v odd j t)
  width : ∀ odd j, j<fftBiplexBusNum p → ∀ t≤T, (v odd j t).ty.w=2*p.inputBitWidth

/-- Fitted source lanes produce a fitted combined bus; the general bus equation
above remains valid without this optional extra hypothesis. -/
theorem fbrPacked_fit (p : FftBiplexP) (v : Bool → ℕ → ℕ → TV) (odd : Bool) (t : ℕ)
    (hf : ∀ j<fftBiplexBusNum p, (v odd j t).bits<2^(2*p.inputBitWidth)) :
    fbrPacked p v odd t<2^(fftBiplexBusNum p*(2*p.inputBitWidth)) := by
  let xs := (List.range (fftBiplexBusNum p)).map fun j => ((v odd j t).bits,2*p.inputBitWidth)
  have hfit : Casper.Fits xs := by
    intro pair hpair
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hpair
    exact hf j (List.mem_range.mp hj)
  have h := Casper.concat_lt xs hfit
  simpa [fbrPacked,xs,Function.comp_def] using h

/-- A fitted lane is recovered exactly from its actual source bus position. -/
theorem fbrPacked_field (p : FftBiplexP) (v : Bool → ℕ → ℕ → TV) (odd : Bool) (t j : ℕ)
    (hj : j<fftBiplexBusNum p)
    (hf : ∀ k<fftBiplexBusNum p, (v odd k t).bits<2^(2*p.inputBitWidth)) :
    Casper.field (List.replicate (fftBiplexBusNum p) (2*p.inputBitWidth))
      (fbrPacked p v odd t) j=(v odd j t).bits := by
  let xs := (List.range (fftBiplexBusNum p)).map fun k => ((v odd k t).bits,2*p.inputBitWidth)
  have hfit : Casper.Fits xs := by
    intro pair hpair
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hpair
    exact hf k (List.mem_range.mp hk)
  have hlen : j<xs.length := by simp [xs,hj]
  have h := Casper.field_concat xs hfit j hlen
  simpa [fbrPacked,xs,Function.comp_def,hj] using h

theorem fbrBus_uniform (p : FftBiplexP) (ins : Array FbrStream) (T t : ℕ)
    (odd : Bool) (hb : 0<fftBiplexBusNum p) (ht : t≤T)
    (tyShift : Ty) (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst) :
    ((fbrAt (fbrBus p ins T odd) T 0)[t]?).getD none=
      some ⟨{w:=fftBiplexBusNum p*(2*p.inputBitWidth)},fbrPacked p v odd t⟩ := by
  have h := fbrBus_value p ins T t odd hb ht (fun j => v odd j t)
    (fun j hj => H.data odd j hj t ht)
  have hw : (List.range (fftBiplexBusNum p)).map (fun j => (v odd j t).ty.w)=
      (List.range (fftBiplexBusNum p)).map (fun _ => 2*p.inputBitWidth) := by
    apply List.map_congr_left
    intro j hj
    exact H.width odd j (List.mem_range.mp hj) t ht
  have hp : (List.range (fftBiplexBusNum p)).map (fun j => ((v odd j t).bits,(v odd j t).ty.w))=
      (List.range (fftBiplexBusNum p)).map (fun j => ((v odd j t).bits,2*p.inputBitWidth)) := by
    apply List.map_congr_left
    intro j hj
    rw [H.width odd j (List.mem_range.mp hj) t ht]
  rw [hw,hp] at h
  simpa [fbrPacked] using h

/-- The source's bit-growth cap must not narrow the core's first input width. -/
theorem fbrCore_initial_width (p : FftBiplexP)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits) :
    fsdPackedWidth (biplexCoreStageParams (fftBiplexCoreParams p) 1)=
      fftBiplexBusNum p*(2*p.inputBitWidth) := by
  have hc' : (fftBiplexCoreParams p).bitgrowth=true →
      (fftBiplexCoreParams p).inputBitWidth≤(fftBiplexCoreParams p).maxBits := by
    simpa [fftBiplexCoreParams] using hc
  change 2*(fftBiplexCoreParams p).nInputs*
    biplexCoreStageWidth (fftBiplexCoreParams p) 1 = _
  rw [biplexCore_stage_width_one_of_cap _ hc']
  simp only [fftBiplexCoreParams,fftBiplexBusNum]
  ring

theorem fbrCoreInputs_sync (p : FftBiplexP) (ins : Array FbrStream) (T t : ℕ)
    (ht : t≤T) :
    ((fbrCoreInputs p ins T)[0]?.bind (·[t]?)).getD none=
      (ins[0]?.bind (·[t]?)).getD none := by
  cases hp : p.async <;> simp [fbrCoreInputs,hp,fbrInput_sample _ _ _ _ ht]

theorem fbrCoreInputs_shift (p : FftBiplexP) (ins : Array FbrStream) (T t : ℕ)
    (ht : t≤T) :
    ((fbrCoreInputs p ins T)[1]?.bind (·[t]?)).getD none=
      (ins[1]?.bind (·[t]?)).getD none := by
  cases hp : p.async <;> simp [fbrCoreInputs,hp,fbrInput_sample _ _ _ _ ht]

theorem fbrCoreInputs_bus (p : FftBiplexP) (ins : Array FbrStream) (T t : ℕ)
    (odd : Bool) :
    ((fbrCoreInputs p ins T)[if odd then 3 else 2]?.bind (·[t]?)).getD none=
      ((fbrAt (fbrBus p ins T odd) T 0)[t]?).getD none := by
  cases hp : p.async <;> cases odd <;> simp [fbrCoreInputs,hp]

/-- Real wrapper inputs establish the actual synchronous core's full finite
prefix, including its Boolean sync tag and unchanged shift word. -/
theorem fbrCore_input_prefix (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (tyShift : Ty) (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst) :
    BiplexCoreSyncInputPrefix (fftBiplexCoreParams p) (fbrCoreInputs p ins T) T tyShift
      (fbrPacked p v false) (fbrPacked p v true) shift rst := by
  constructor
  · intro t ht
    rw [show ((fbrCoreInputs p ins T)[2]?.bind (·[t]?)).getD none=
      ((fbrAt (fbrBus p ins T false) T 0)[t]?).getD none from fbrCoreInputs_bus p ins T t false]
    rw [fbrBus_uniform p ins T t false hb ht tyShift v shift rst H,fbrCore_initial_width p hc]
  · intro t ht
    rw [show ((fbrCoreInputs p ins T)[3]?.bind (·[t]?)).getD none=
      ((fbrAt (fbrBus p ins T true) T 0)[t]?).getD none from fbrCoreInputs_bus p ins T t true]
    rw [fbrBus_uniform p ins T t true hb ht tyShift v shift rst H,fbrCore_initial_width p hc]
  · intro t ht
    rw [fbrCoreInputs_sync p ins T t ht,H.sync t ht]
  · intro k hk hN hg hh t ht
    rw [fbrCoreInputs_shift p ins T t ht,H.shift t ht]

end Casper.Blocks
