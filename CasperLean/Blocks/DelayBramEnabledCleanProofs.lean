/- Cleanup inertia for the source's enabled BRAM-delay drawing.
The pinned MATLAB initializer ends with clean_blocks. Its RAM metadata spells
write_mode as "Read before write", whereas the Lean drawing spells it
"Read Before Write". This theorem concerns graph cleanup, not equivalence of
those external configuration strings. -/
import CasperLean.Blocks.DelayBramEnabledProofs

namespace Casper.Blocks
open Casper.HW

/-- Every input is driven and every node is connected, so the final source
cleanup preserves the enabled drawing throughout the supported latency domain. -/
theorem delayBramEnabledDrawing_clean (D L : ℕ) (dsp : Bool) (_hL : 2 ≤ L) :
    (delayBramEnabledDrawing D L dsp).clean = delayBramEnabledDrawing D L dsp := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    simp only [delayBramEnabledDrawing,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false,List.mem_map,List.mem_range] at hb
    rcases hb with ((h | h | h | h) | ⟨k,hk,h⟩) | h
    all_goals cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have hj0 : j = 0 := by simpa [delayBramEnabledCounter,Prim.arity] using hj
      subst j
      simp [delayBramEnabled_driver_counter]
    · have hj4 : j < 4 := hj
      interval_cases j <;> simp [delayBramEnabled_driver_ram_addr,delayBramEnabled_driver_ram_data,
        delayBramEnabled_driver_ram_write,delayBramEnabled_driver_ram_enable]
    · have hj2 : j < 2 := hj
      interval_cases j
      · simp [delayBramEnabled_driver_register_data D L k dsp hk]
      · simp [delayBramEnabled_driver_register_enable D L k dsp hk]
    · have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [delayBramEnabled_driver_out]
  · intro b p hb
    simp only [delayBramEnabledDrawing,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false,List.mem_map,List.mem_range] at hb
    rcases hb with ((h | h | h | h) | ⟨k,hk,h⟩) | h
    all_goals cases h
    · exact ⟨⟨.din,1,.ram,2⟩,by simp [delayBramEnabledDrawing],by simp⟩
    · exact ⟨⟨.en,1,.counter,1⟩,by simp [delayBramEnabledDrawing],by simp⟩
    · exact ⟨⟨.counter,1,.ram,1⟩,by simp [delayBramEnabledDrawing],by simp⟩
    · exact ⟨⟨.counter,1,.ram,1⟩,by simp [delayBramEnabledDrawing],by simp⟩
    · exact ⟨⟨.en,1,.d (k+1),2⟩,by simp [delayBramEnabledDrawing,hk],by simp⟩
    · exact ⟨⟨.d (L-1),1,.dout,1⟩,by simp [delayBramEnabledDrawing],by simp⟩

end Casper.Blocks
