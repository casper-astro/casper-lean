/- Actual enabled BRAM delay drawing, including its register chain. -/
import CasperLean.Blocks.DelayBramProofs
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

def delayBramEnabledParams (D L : ℕ) (dsp : Bool) : DelayBramP := ⟨D,L,dsp,true⟩

def delayBramEnabledCounterParams (D L : ℕ) (dsp : Bool) : List (String × String) :=
  [("cnt_type", "Count Limited"), ("operation", "Up"), ("cnt_to", toString (D-L-1)),
   ("start_count", "0"), ("cnt_by_val", "1"), ("en", "on"),
   ("use_behavioral_HDL", Prim.onOff (!dsp)), ("n_bits", toString (delayBramBitwidth D)),
   ("bin_pt", "0"), ("use_rpm", Prim.onOff dsp),
   ("implementation", if dsp then "DSP48" else "Fabric")]

def delayBramEnabledCounter (D L : ℕ) (dsp : Bool) : Prim :=
  .lib "xbsIndex_r4/Counter" (delayBramEnabledCounterParams D L dsp) 1 1
    (countLimitedSem (delayBramBitwidth D) (D-L-1) true)

def delayBramEnabledRamParams (D : ℕ) : List (String × String) :=
  [("depth", toString (2 ^ delayBramBitwidth D)), ("initVector", "0"),
   ("distributed_mem", "Block RAM"), ("write_mode", "Read Before Write"),
   ("en", "on"), ("optimize", "Area"), ("latency", "1")]

def delayBramEnabledRam (D : ℕ) : Prim :=
  .lib "xbsIndex_r4/Single Port RAM" (delayBramEnabledRamParams D) 4 1
    (spramSem (2 ^ delayBramBitwidth D) 1 true)

def delayBramEnabledRegister : Prim :=
  .lib "xbsIndex_r4/Delay" [("latency", "1"), ("en", "on"), ("reg_retiming", "on")]
    2 1 delayEnSem

private def dbeName : DelayBramV → String
  | .din => "din" | .en => "en" | .const => "constant" | .counter => "counter"
  | .ram => "ram" | .dout => "dout" | .d k => s!"d{k}"

/-- For RAM latency at least two, the source emits the enabled RAM followed
by exactly L-1 one-cycle enabled registers and one physical output. -/
def delayBramEnabledDrawing (D L : ℕ) (dsp : Bool) : Netlist DelayBramV where
  blocks := [(.din,.inport 1),(.en,.inport 2),
    (.counter,delayBramEnabledCounter D L dsp),(.ram,delayBramEnabledRam D)] ++
    (List.range (L-1)).map (fun k => (.d (k+1),delayBramEnabledRegister)) ++ [(.dout,.outport 1)]
  wires := [⟨.counter,1,.ram,1⟩,⟨.din,1,.ram,2⟩,
    ⟨.en,1,.counter,1⟩,⟨.en,1,.ram,3⟩,⟨.en,1,.ram,4⟩] ++
    (List.range (L-1)).map (fun k => ⟨.en,1,.d (k+1),2⟩) ++
    (List.range (L-1)).map (fun k =>
      if k = 0 then ⟨.ram,1,.d 1,1⟩ else ⟨.d k,1,.d (k+1),1⟩) ++
    [⟨.d (L-1),1,.dout,1⟩]
  name := dbeName

theorem delayBramEnabled_generate (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (hD : L+1 < D) :
    delayBram (delayBramEnabledParams D L dsp) = .ok (delayBramEnabledDrawing D L dsp) := by
  have hz : D ≠ 0 := by omega
  have hlarge : ¬ (D : ℤ) ≤ (L : ℤ)+1 := by omega
  have hk : L-1 ≠ 0 := by omega
  simp [delayBram,delayBramEnabledParams,delayBramEnabledDrawing,
    delayBramEnabledCounter,delayBramEnabledCounterParams,delayBramEnabledRam,
    delayBramEnabledRamParams,delayBramEnabledRegister,hz,hlarge,hk,Prim.onOff]
  rfl

def delayBramEnabledNode (L i : ℕ) : DelayBramV :=
  if i = 0 then .din else if i = 1 then .en else if i = 2 then .counter
  else if i = 3 then .ram else if i < L+3 then .d (i-3) else .dout

def delayBramEnabledPrim (D L : ℕ) (dsp : Bool) (i : ℕ) : Prim :=
  if i = 0 then .inport 1 else if i = 1 then .inport 2
  else if i = 2 then delayBramEnabledCounter D L dsp
  else if i = 3 then delayBramEnabledRam D
  else if i < L+3 then delayBramEnabledRegister else .outport 1

theorem delayBramEnabledDrawing_length (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) :
    (delayBramEnabledDrawing D L dsp).blocks.length = L+4 := by
  simp [delayBramEnabledDrawing]
  omega

theorem delayBramEnabledDrawing_block (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L)
    (i : ℕ) (hi : i < L+4) :
    (delayBramEnabledDrawing D L dsp).blocks[i]? =
      some (delayBramEnabledNode L i,delayBramEnabledPrim D L dsp i) := by
  by_cases h4 : i < 4
  · interval_cases i <;> simp [delayBramEnabledDrawing,delayBramEnabledNode,delayBramEnabledPrim]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k+4 := ⟨i-4, by omega⟩
    by_cases hk : k < L-1
    · have hreg : k+4 < L+3 := by omega
      simp [delayBramEnabledDrawing, List.getElem?_append,
        delayBramEnabledNode, delayBramEnabledPrim, hk, hreg]
    · have he : k = L-1 := by omega
      subst k
      have hreg : ¬ L-1+4 < L+3 := by omega
      simp [delayBramEnabledDrawing,
        delayBramEnabledNode, delayBramEnabledPrim, hreg]

private theorem dbe_nodup (D L : ℕ) (dsp : Bool) :
    ((delayBramEnabledDrawing D L dsp).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun k : ℕ => DelayBramV.d (k+1)) := by
    intro i j h
    have := DelayBramV.d.inj h
    omega
  have hn := List.Nodup.map hinj (List.nodup_range (n := L-1))
  simp [delayBramEnabledDrawing, List.map_append, List.map_map,
    Function.comp_def, List.nodup_append, hn]

theorem delayBramEnabledDrawing_find (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L)
    (i : ℕ) (hi : i < L+4) :
    (delayBramEnabledDrawing D L dsp).blocks.toArray.findIdx?
      (fun b => b.1 = delayBramEnabledNode L i) = some i := by
  have hget := delayBramEnabledDrawing_block D L dsp hL i hi
  obtain ⟨hib, he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hib, ?_, ?_⟩
  · simp [List.getElem_toArray, he]
  · intro j hj hjmatch
    have hjb : j < (delayBramEnabledDrawing D L dsp).blocks.length := by omega
    have hjEq : ((delayBramEnabledDrawing D L dsp).blocks[j]'hjb).1 =
        delayBramEnabledNode L i := by simpa [List.getElem_toArray] using hjmatch
    have hids : (((delayBramEnabledDrawing D L dsp).blocks.map Prod.fst)[j]'(by simpa using hjb)) =
        (((delayBramEnabledDrawing D L dsp).blocks.map Prod.fst)[i]'(by simpa using hib)) := by
      simpa [List.getElem_map, he] using hjEq
    have : j = i := (dbe_nodup D L dsp).getElem_inj_iff.mp hids
    omega

theorem delayBramEnabled_driver_counter (D L : ℕ) (dsp : Bool) :
    (delayBramEnabledDrawing D L dsp).driver .counter 1 = some (.en,1) := by
  simp [Netlist.driver, delayBramEnabledDrawing]

theorem delayBramEnabled_driver_ram_addr (D L : ℕ) (dsp : Bool) :
    (delayBramEnabledDrawing D L dsp).driver .ram 1 = some (.counter,1) := by
  simp [Netlist.driver, delayBramEnabledDrawing]

theorem delayBramEnabled_driver_ram_data (D L : ℕ) (dsp : Bool) :
    (delayBramEnabledDrawing D L dsp).driver .ram 2 = some (.din,1) := by
  simp [Netlist.driver, delayBramEnabledDrawing]

theorem delayBramEnabled_driver_ram_write (D L : ℕ) (dsp : Bool) :
    (delayBramEnabledDrawing D L dsp).driver .ram 3 = some (.en,1) := by
  simp [Netlist.driver, delayBramEnabledDrawing]

theorem delayBramEnabled_driver_ram_enable (D L : ℕ) (dsp : Bool) :
    (delayBramEnabledDrawing D L dsp).driver .ram 4 = some (.en,1) := by
  simp [Netlist.driver, delayBramEnabledDrawing]

theorem delayBramEnabled_driver_register_enable (D L k : ℕ) (dsp : Bool) (hk : k < L-1) :
    (delayBramEnabledDrawing D L dsp).driver (.d (k+1)) 2 = some (.en,1) := by
  apply Netlist.driver_of_unique
  · simp [delayBramEnabledDrawing, hk]
  · intro w hw hd hp
    simp only [delayBramEnabledDrawing, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hw
    rcases hw with (((rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | rfl
    all_goals (try split_ifs at hd hp ⊢) <;> simp_all

theorem delayBramEnabled_driver_register_data (D L k : ℕ) (dsp : Bool) (hk : k < L-1) :
    (delayBramEnabledDrawing D L dsp).driver (.d (k+1)) 1 =
      some (if k = 0 then .ram else .d k,1) := by
  apply Netlist.driver_of_unique
  · simp only [delayBramEnabledDrawing, List.mem_append]
    apply Or.inl
    apply Or.inr
    apply List.mem_map.mpr
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    split_ifs <;> simp_all
  · intro w hw hd hp
    simp only [delayBramEnabledDrawing, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hw
    rcases hw with (((rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | rfl
    all_goals (try split_ifs at hd hp ⊢) <;> simp_all

theorem delayBramEnabled_driver_out (D L : ℕ) (dsp : Bool) :
    (delayBramEnabledDrawing D L dsp).driver .dout 1 = some (.d (L-1),1) := by
  apply Netlist.driver_of_unique
  · simp [delayBramEnabledDrawing]
  · intro w hw hd hp
    simp only [delayBramEnabledDrawing, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hw
    rcases hw with (((rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | rfl
    all_goals try simp_all
    all_goals split_ifs at hd hp ⊢

end Casper.Blocks
