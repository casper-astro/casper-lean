/- Symbolic post-translation UserData binding from bus_single_port_ram_init.m
at 0b8150e7eac330f9a32a30974579a92c6bc01218, lines 337–360.
Pinned source SHA256 fb21a65d44443951eed30f56211ee50b9eba5cd5bb7b523bf30acc9a7c2b3c0b.

The source transposes each translated matrix column, converts it to double,
stores it in UserData.initVector, then binds the RAM initVector mask to getfield.
This module starts AFTER numerical resolution into actual memory words. It
represents structured UserData explicitly, which Prim's string metadata cannot.
It does NOT formalize doubles2unsigned, uint64-to-double conversion, or Xilinx
interpretation of those doubles, and does not change the FFT's zero-only model.
-/
import CasperLean.Blocks.BusSinglePortRamInitWashout

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Already resolved physical initial memory words, indexed by source matrix
row (address) and column (bank). No assertion about numerical translation is
part of this context. In particular these words need not be zero. -/
structure BusSpramResolvedImage (p : BusSinglePortRamZeroP) (word : ℕ) where
  words : Fin p.depth → Fin (busSpramZeroCount p word) → ℕ

/-- The structured payload omitted by the old string-only Prim metadata. -/
structure BusSpramRamUserData where
  initVector : List ℕ

/-- Source `translated_init_vecs(:,bram_index)'`, with zero-based bank indices.
The branch outside the drawn bank set is unused by the source suffix. -/
def busSpramResolvedUserData (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) (i : ℕ) : BusSpramRamUserData :=
  ⟨if hi : i<busSpramZeroCount p word then
    List.ofFn (fun r : Fin p.depth => image.words r ⟨i,hi⟩) else []⟩

/-- A source UserData column does not depend on the runtime input type. -/
def busSpramResolvedInit (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) (i : ℕ) (_ty : Ty) : List ℕ :=
  (busSpramResolvedUserData p word image i).initVector

/-- Resolve the getfield mask to the structured payload in the actual scalar
RAM semantics. The unchanged async branch remains the old zero model; all
initialized binding results explicitly require synchronous operation. -/
def busSpramUserDataPrim (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) : BSR → Prim
  | .bram i =>
    if p.async then busSpramZeroRam p else
      .lib "xbsIndex_r4/Single Port RAM"
        [("UserDataPersistent","on"),("depth",toString p.depth),
          ("write_mode","Read Before Write"),("en",Prim.onOff p.async),
          ("optimize",p.optimization),("distributed_mem",p.memType),
          ("latency",toString p.bramLatency),
          ("initVector","getfield(get_param(gcb, 'UserData'), 'initVector')")]
        3 1 (spramInitSem p.depth p.bramLatency
          (fun _ => (busSpramResolvedUserData p word image i).initVector))
  | key => busSpramZeroPrim p word key

/-- Post-translation source suffix: original ordered nodes/wires and explicit
bank payload binding. This is a conditional transcription boundary, not a
proof that the full MATLAB numeric initializer returns `image`. -/
def busSpramUserDataRaw (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) : Netlist BSR :=
  ⟨(busSpramZeroNodes p word).map (fun key => (key,busSpramUserDataPrim p word image key)),
    busSpramZeroWires p word,busSpramZeroName⟩

theorem busSpramResolvedUserData_length (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) (i : ℕ) (hi : i<busSpramZeroCount p word) :
    (busSpramResolvedUserData p word image i).initVector.length=p.depth := by
  simp [busSpramResolvedUserData,hi]

theorem busSpramResolvedUserData_entry (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) (i : ℕ) (hi : i<busSpramZeroCount p word)
    (r : Fin p.depth) :
    (busSpramResolvedUserData p word image i).initVector.getD r.val 0=image.words r ⟨i,hi⟩ := by
  simp [busSpramResolvedUserData,hi,List.getD]

theorem busSpramResolvedInit_type_independent (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) (i : ℕ) (ty₁ ty₂ : Ty) :
    busSpramResolvedInit p word image i ty₁=busSpramResolvedInit p word image i ty₂ := rfl

theorem busSpramUserDataRaw_eq (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) :
    busSpramUserDataRaw p word image =
      busSpramInitRaw p word (busSpramResolvedInit p word image) := by
  unfold busSpramUserDataRaw busSpramInitRaw
  congr 1

/-- The initial fold state really contains the same UserData column, rather
than merely sharing a string mask or unrelated semantic function. -/
theorem busSpramUserData_initial_memory (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) (ins : Array BszStream)
    (i : ℕ) (hi : i<busSpramZeroCount p word) (r : Fin p.depth) :
    (rdoInitState p.depth (busSpramResolvedInit p word image i) ins 0).1[r.val]! =
      image.words r ⟨i,hi⟩ := by
  simp only [rdoInitState,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Array.getElem?_map,Array.getElem?_range,r.isLt,↓reduceIte,Option.map_some,
    Option.getD_some,busSpramResolvedInit]
  exact busSpramResolvedUserData_entry p word image i hi r

/-- Actual full optional runner of the explicitly resolved suffix. -/
theorem busSpramUserDataRaw_run (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) (ins : Array BszStream) (T : ℕ) :
    (busSpramUserDataRaw p word image).run ins T =
      busSpramInitOutputs p word (busSpramResolvedInit p word image) ins T := by
  rw [busSpramUserDataRaw_eq,busSpramInitRaw_run]

/-- Once washed out, every possible resolved source payload gives the same
packed data. Numeric accuracy of the initializer is unnecessary for this
conditional post-translation suffix theorem. -/
theorem busSpramUserData_sem_data_after (p : BusSinglePortRamZeroP) (word : ℕ)
    (image : BusSpramResolvedImage p word) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T)
    (hsync : p.async=false) (haReg : p.addrRegister=true)
    (hdReg : p.dinRegister=true) (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hwe : ∀ u≤T, h.we u=1)
    (hsettled : p.depth+p.fanLatency+p.bramLatency ≤ t) :
    ((Netlist.sem fuel (.ok (busSpramUserDataRaw p word image).clean) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨{w:=busSpramZeroBits p},
        h.data (t-(p.depth+p.fanLatency+p.bramLatency)) % 2^busSpramZeroBits p⟩ := by
  rw [busSpramUserDataRaw_eq]
  exact busSpramInitRaw_sem_data_after p word _ ins T t fuel h ht hsync
    haReg hdReg hwReg haddr hwe hsettled

end Casper.Blocks
