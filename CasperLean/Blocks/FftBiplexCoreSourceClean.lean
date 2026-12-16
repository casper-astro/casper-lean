/- Cleanup of the actual stream-indexed fft_biplex source graph. -/
import CasperLean.Blocks.FftBiplexCoreSourceStructure

namespace Casper.Blocks
open Casper.HW

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Every input is wired and every source node has a connection. -/
theorem fftBiplexCoreSourceRaw_clean (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) :
    (fftBiplexCoreSourceRaw p core).clean=fftBiplexCoreSourceRaw p core := by
  apply Netlist.clean_eq_self
  · intro b prim hb j hj
    simp [fftBiplexCoreSourceRaw,fftBiplexDataNodes,List.mem_flatMap] at hb
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨hp,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨s,hs,n,hn,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp [fftBiplexBus,fftBiplexSplit,fftBiplexCoreSourcePrim,fftBiplexUnscramblerPrim,
      Prim.arity] at hj
    all_goals try solve | exact fftBiplex_bus_driver p false j hj
    all_goals try solve | exact fftBiplex_bus_driver p true j hj
    all_goals try solve
      | have hj0 : j=0 := by omega
        subst j
        exact fftBiplex_driver_of_wire p _ (fftBiplex_data_output_wire p s n hs hn)
    all_goals have hj5 : j<5 := by first | omega | (split_ifs at hj <;> omega)
    all_goals interval_cases j
    all_goals try solve | omega
    all_goals try solve | cases hp' : p.async <;> simp [hp'] at hj
    all_goals first
      | exact fftBiplex_driver_of_wire p ⟨.unscrambler,1,.evenSplit,1⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.unscrambler,2,.oddSplit,1⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.unscrambler,3,.syncOut,1⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.core,4,.overflow,1⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.unscrambler,4,.valid,1⟩ (by simp [fftBiplexRaw,hp])
      | exact fftBiplex_driver_of_wire p ⟨.sync,1,.core,1⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.shift,1,.core,2⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.evenBus,1,.core,3⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.oddBus,1,.core,4⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.en,1,.core,5⟩ (by simp [fftBiplexRaw]; cases hp : p.async <;> simp_all)
      | exact fftBiplex_driver_of_wire p ⟨.core,2,.unscrambler,1⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.core,3,.unscrambler,2⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.core,1,.unscrambler,3⟩ (by simp [fftBiplexRaw])
      | exact fftBiplex_driver_of_wire p ⟨.core,5,.unscrambler,4⟩ (by simp [fftBiplexRaw]; cases hp : p.async <;> simp_all)
  · intro b prim hb
    simp [fftBiplexCoreSourceRaw,fftBiplexDataNodes,List.mem_flatMap] at hb
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨hp,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨s,hs,n,hn,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals try solve
      | exact ⟨_,fftBiplex_data_input_wire p s n hs hn,Or.inl rfl⟩
      | exact ⟨_,fftBiplex_data_output_wire p s n hs hn,Or.inr rfl⟩
    all_goals first
      | exact ⟨⟨.evenBus,1,.core,3⟩,by simp [fftBiplexCoreSourceRaw],Or.inl rfl⟩
      | exact ⟨⟨.oddBus,1,.core,4⟩,by simp [fftBiplexCoreSourceRaw],Or.inl rfl⟩
      | exact ⟨⟨.unscrambler,1,.evenSplit,1⟩,by simp [fftBiplexCoreSourceRaw],Or.inr rfl⟩
      | exact ⟨⟨.unscrambler,2,.oddSplit,1⟩,by simp [fftBiplexCoreSourceRaw],Or.inr rfl⟩
      | exact ⟨⟨.sync,1,.core,1⟩,by simp [fftBiplexCoreSourceRaw],Or.inl rfl⟩
      | exact ⟨⟨.shift,1,.core,2⟩,by simp [fftBiplexCoreSourceRaw],Or.inl rfl⟩
      | exact ⟨⟨.unscrambler,3,.syncOut,1⟩,by simp [fftBiplexCoreSourceRaw],Or.inr rfl⟩
      | exact ⟨⟨.core,4,.overflow,1⟩,by simp [fftBiplexCoreSourceRaw],Or.inr rfl⟩
      | exact ⟨⟨.en,1,.core,5⟩,by simp [fftBiplexCoreSourceRaw,hp],Or.inl rfl⟩
      | exact ⟨⟨.unscrambler,4,.valid,1⟩,by simp [fftBiplexCoreSourceRaw,hp],Or.inr rfl⟩
      | exact ⟨⟨.sync,1,.core,1⟩,by simp [fftBiplexCoreSourceRaw],Or.inr rfl⟩
      | exact ⟨⟨.core,1,.unscrambler,3⟩,by simp [fftBiplexCoreSourceRaw],Or.inr rfl⟩


end Casper.Blocks
