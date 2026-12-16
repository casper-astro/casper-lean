/- Structural facts for the source wrapper's stream/lane-indexed physical wires. -/
import CasperLean.Blocks.FftBiplexProofs
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

/-- Each source data input is connected to its original even/odd bus slot. -/
theorem fftBiplex_data_input_wire (p : FftBiplexP) (s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (⟨.dataIn s n,1,(if n%2=0 then .evenBus else .oddBus),
      (s*(2*p.nInputs)+n)/2+1⟩ : Wire FftBiplexV) ∈ (fftBiplexRaw p).wires := by
  have hm : (⟨.dataIn s n,1,(if n%2=0 then .evenBus else .oddBus),
      (s*(2*p.nInputs)+n)/2+1⟩ : Wire FftBiplexV) ∈ fftBiplexDataWires p := by
    apply List.mem_flatMap.mpr
    refine ⟨s,List.mem_range.mpr hs,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨n,List.mem_range.mpr hn,by simp⟩
  simp only [fftBiplexRaw,List.mem_append,hm,true_or]

/-- Each source data output is driven by its original even/odd splitter slot. -/
theorem fftBiplex_data_output_wire (p : FftBiplexP) (s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (⟨(if (s*(2*p.nInputs)+n)%2=0 then .evenSplit else .oddSplit),
      (s*(2*p.nInputs)+n)/2+1,.dataOut s n,1⟩ : Wire FftBiplexV) ∈ (fftBiplexRaw p).wires := by
  have hm : (⟨(if (s*(2*p.nInputs)+n)%2=0 then .evenSplit else .oddSplit),
      (s*(2*p.nInputs)+n)/2+1,.dataOut s n,1⟩ : Wire FftBiplexV) ∈ fftBiplexDataWires p := by
    apply List.mem_flatMap.mpr
    refine ⟨s,List.mem_range.mpr hs,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨n,List.mem_range.mpr hn,by simp⟩
  simp only [fftBiplexRaw,List.mem_append,hm,true_or]

theorem fftBiplex_driver_of_wire (p : FftBiplexP) (w : Wire FftBiplexV)
    (hw : w ∈ (fftBiplexRaw p).wires) :
    ((fftBiplexRaw p).driver w.dst w.dp).isSome=true := by
  unfold Netlist.driver
  cases hf : (fftBiplexRaw p).wires.find? (fun v => v.dst=w.dst ∧ v.dp=w.dp) with
  | none =>
    have hn := List.find?_eq_none.mp hf w hw
    simp at hn
  | some v => simp

/-- Every physical bus-creator input has a real source port, including the
cross-stream quotient/remainder indexing used by the initializer. -/
theorem fftBiplex_bus_driver (p : FftBiplexP) (odd : Bool) (j : ℕ)
    (hj : j<fftBiplexBusNum p) :
    ((fftBiplexRaw p).driver (if odd then .oddBus else .evenBus) (j+1)).isSome=true := by
  have hn : 0<p.nInputs := by
    by_contra h
    have : p.nInputs=0 := by omega
    simp [fftBiplexBusNum,this] at hj
  let s := j/p.nInputs
  let r := j%p.nInputs
  have hs : s<p.nStreams := by
    apply (Nat.div_lt_iff_lt_mul hn).2
    simpa [fftBiplexBusNum,Nat.mul_comm] using hj
  have hr : r<p.nInputs := Nat.mod_lt _ hn
  have hsum : s*p.nInputs+r=j := by
    have hm := Nat.mod_add_div j p.nInputs
    simpa [s,r,Nat.add_comm,Nat.mul_comm] using hm
  let n := 2*r+(if odd then 1 else 0)
  have hn' : n<2*p.nInputs := by cases odd <;> simp [n] <;> omega
  have hindex : (s*(2*p.nInputs)+n)/2=j := by
    have he : s*(2*p.nInputs)+n=2*j+(if odd then 1 else 0) := by
      rw [←hsum]
      simp only [n]
      ring
    rw [he]
    cases odd
    · simp
    · simp
      omega
  have hparity : (n%2=0) ↔ odd=false := by
    cases odd <;> simp [n,Nat.add_mod]
  have hw := fftBiplex_data_input_wire p s n hs hn'
  cases odd
  · have hp : n%2=0 := hparity.mpr rfl
    have hw' : (⟨.dataIn s n,1,.evenBus,j+1⟩ : Wire FftBiplexV) ∈ (fftBiplexRaw p).wires := by
      simpa [hp,hindex] using hw
    exact fftBiplex_driver_of_wire p _ hw'
  · have hp : n%2≠0 := by intro h; have := hparity.mp h; contradiction
    have hw' : (⟨.dataIn s n,1,.oddBus,j+1⟩ : Wire FftBiplexV) ∈ (fftBiplexRaw p).wires := by
      simpa [hp,hindex] using hw
    exact fftBiplex_driver_of_wire p _ hw'

end Casper.Blocks
