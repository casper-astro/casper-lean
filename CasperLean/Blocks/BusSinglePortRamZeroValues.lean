/- Finite-prefix values of the actual banked RAM input stages. -/
import CasperLean.Blocks.BusSinglePortRamZeroEquations
import CasperLean.Blocks.BusReplicateTreeRunProofs
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusExpandEqualRunProofs
import CasperLean.Blocks.BusExpandEqualBoolRunProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source input stream sample, including a missing input. -/
theorem busSpramZeroInput_sample (ins : Array BszStream) (T port t : ℕ)
    (ht : t≤T) :
    (busSpramZeroInput ins T port)[t]?.getD none =
      (ins[port-1]?.bind (·[t]?)).getD none := by
  simp [busSpramZeroInput,show t<T+1 by omega]

theorem busSpramZeroPort_sample (outs : BszOutputs) (T q t : ℕ) :
    (busSpramZeroPort T outs (q+1))[t]?.getD none =
      (outs[q]?.bind (·[t]?)).getD none := by
  simpa [busSpramZeroPort,busSpramZeroNone] using run_sample_default outs q T t

/-- Equal-size mode reads the first width, binary-point, and type entry on
every iteration. The source's full repeated vectors equal singleton vectors. -/
theorem busSpramZeroEqual_generator_normalize (N w : ℕ) (bp code : ℤ)
    (hN : 0<N) :
    busExpand ⟨true,N,List.replicate N (w:ℤ),List.replicate N bp,
      List.replicate N code⟩ =
    busExpand ⟨true,N,[w],[bp],[code]⟩ := by
  simp [busExpand,hN]

/-- Exact nested bus_replicate value for any source control input.
Positive tree latency keeps the original Float-derived `TreeValid` premise. -/
theorem busSpramZeroRep_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (register : Bool) (implementation : String)
    (ins : Array BszStream) (T t port : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0 < (if register then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if register then p.fanLatency else 0,false,
        implementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hx : ∀ s≤T, (ins[port-1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (ht : t≤T) :
    ((runBlockStreams ins T (busSpramZeroRep p word register implementation)
      [busSpramZeroInput ins T port])[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroReplications p word*ty.w},
        replicatedBits (busSpramZeroReplications p word) ty.w
          (delayed (if register then p.fanLatency else 0) 0 x t)⟩ := by
  let R := busSpramZeroReplications p word
  let L := if register then p.fanLatency else 0
  let beh := implementation="behavioral"
  let child : BusReplicateP := ⟨R,L,false,beh⟩
  let src := #[busSpramZeroInput ins T port]
  have hsrc : ∀ s≤T, (src[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩ := by
    intro s hs
    simpa [src,busSpramZeroInput_sample ins T port s hs] using hx s hs
  have hrun :
      ((runBlockStreams ins T (busSpramZeroRep p word register implementation)
        [busSpramZeroInput ins T port])[0]?.bind (·[t]?)).getD none =
      ((Netlist.sem 64 (busReplicate child) src T)[0]?.bind (·[t]?)).getD none := by
    simp [busSpramZeroRep,runBlockStreams,run_sample_default,child,src,R,L,beh]
  rw [hrun]
  by_cases hL : L=0
  · have h := busReplicate_zero_sem_value R hR beh 64 T t src ⟨ty,x t⟩ ht (hsrc t ht)
    simpa [src,R,L,beh,child,hL,
      replicatedBits,List.map_const'] using h
  · have hpos : 0<L := by omega
    have hv : child.TreeValid := by simpa [child,R,L,beh] using htree hpos
    have h := busReplicate_tree_sem_data_value child hv 64 T t src ty x hsrc ht
    simpa [src,R,L,beh,child] using h

/-- The actual address replication child, including the source's register switch. -/
theorem busSpramZeroRepAddr_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0<(if p.addrRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.addrRegister then p.fanLatency else 0,false,
        p.addrImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroRepAddr p word ins T) 1)[t]?.getD none =
      some ⟨{w:=busSpramZeroReplications p word*ty.w},
        replicatedBits (busSpramZeroReplications p word) ty.w
          (delayed (if p.addrRegister then p.fanLatency else 0) 0 x t)⟩ := by
  rw [busSpramZeroPort_sample _ T 0 t]
  simpa [busSpramZeroRepAddr,busSpramZeroRun,busSpramZeroPrim] using
    busSpramZeroRep_value p word p.addrRegister p.addrImplementation ins T t 1 ty x
      hR htree hx ht

/-- The actual write-enable replication child, including the source's register switch. -/
theorem busSpramZeroRepWe_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0<(if p.weRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.weRegister then p.fanLatency else 0,false,
        p.weImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroRepWe p word ins T) 1)[t]?.getD none =
      some ⟨{w:=busSpramZeroReplications p word*ty.w},
        replicatedBits (busSpramZeroReplications p word) ty.w
          (delayed (if p.weRegister then p.fanLatency else 0) 0 x t)⟩ := by
  rw [busSpramZeroPort_sample _ T 0 t]
  simpa [busSpramZeroRepWe,busSpramZeroRun,busSpramZeroPrim] using
    busSpramZeroRep_value p word p.weRegister p.weImplementation ins T t 3 ty x
      hR htree hx ht


/-- The actual enable replication child, including the source's register switch. -/
theorem busSpramZeroRepEn_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0<(if p.enRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.enRegister then p.fanLatency else 0,false,
        p.enImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroRepEn p word ins T) 1)[t]?.getD none =
      some ⟨{w:=busSpramZeroReplications p word*ty.w},
        replicatedBits (busSpramZeroReplications p word) ty.w
          (delayed (if p.enRegister then p.fanLatency else 0) 0 x t)⟩ := by
  rw [busSpramZeroPort_sample _ T 0 t]
  simpa [busSpramZeroRepEn,busSpramZeroRun,busSpramZeroPrim] using
    busSpramZeroRep_value p word p.enRegister p.enImplementation ins T t 4 ty x
      hR htree hx ht

/-- The source's full equal-size vectors use the actual unsigned splitter. -/
theorem busSpramZeroEqual_unsigned_value (N w : ℕ) (hN : 0<N) (hw : 0<w)
    (ins : Array BszStream) (T t q : ℕ) (src : BszStream) (v : TV)
    (hq : q<N) (ht : t≤T) (hvw : v.ty.w=N*w)
    (hx : src[t]?.getD none=some v) :
    ((runBlockStreams ins T (busSpramZeroEqual N w 0) [src])[q]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=w,arith:=.unsigned,bp:=0},
        field (List.replicate N w) v.bits q⟩ := by
  have hrun :
      ((runBlockStreams ins T (busSpramZeroEqual N w 0) [src])[q]?.bind
        (·[t]?)).getD none =
      ((Netlist.sem 64 (busExpand ⟨true,N,List.replicate N (w:ℤ),
        List.replicate N 0,List.replicate N 0⟩) #[src] T)[q]?.bind
        (·[t]?)).getD none := by
    simpa [busSpramZeroEqual] using
      (run_lib_sample ins T "casper_library_flow_control/bus_expand"
        ([("mode","divisions of equal size"),("outputNum",toString N),
          ("outputWidth",mat2str (List.replicate N (w:ℤ))),
          ("outputBinaryPt",mat2str (List.replicate N (0:ℤ))),
          ("outputArithmeticType",mat2str (List.replicate N (0:ℤ)))] ++
          busSpramZeroFormatParams) 1 N
        (Netlist.sem 64 (busExpand ⟨true,N,List.replicate N (w:ℤ),
          List.replicate N 0,List.replicate N 0⟩)) [src] q t hq)
  rw [hrun,busSpramZeroEqual_generator_normalize N w 0 0 hN]
  exact busExpandEqual_sem_value N w 0 false hN hw (by omega) q 64 T t hq ht
    #[src] v hvw (by simpa using hx)

/-- The source write-enable and optional enable splitters produce Boolean bits. -/
theorem busSpramZeroEqual_bool_value (N : ℕ) (hN : 0<N)
    (ins : Array BszStream) (T t q : ℕ) (src : BszStream) (v : TV)
    (hq : q<N) (ht : t≤T) (hvw : v.ty.w=N)
    (hx : src[t]?.getD none=some v) :
    ((runBlockStreams ins T (busSpramZeroEqual N 1 2) [src])[q]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},v.bits / 2^(N-1-q) % 2⟩ := by
  have hrun :
      ((runBlockStreams ins T (busSpramZeroEqual N 1 2) [src])[q]?.bind
        (·[t]?)).getD none =
      ((Netlist.sem 64 (busExpand ⟨true,N,List.replicate N (1:ℤ),
        List.replicate N 0,List.replicate N 2⟩) #[src] T)[q]?.bind
        (·[t]?)).getD none := by
    simpa [busSpramZeroEqual] using
      (run_lib_sample ins T "casper_library_flow_control/bus_expand"
        ([("mode","divisions of equal size"),("outputNum",toString N),
          ("outputWidth",mat2str (List.replicate N (1:ℤ))),
          ("outputBinaryPt",mat2str (List.replicate N (0:ℤ))),
          ("outputArithmeticType",mat2str (List.replicate N (2:ℤ)))] ++
          busSpramZeroFormatParams) 1 N
        (Netlist.sem 64 (busExpand ⟨true,N,List.replicate N (1:ℤ),
          List.replicate N 0,List.replicate N 2⟩)) [src] q t hq)
  rw [hrun]
  have heq := busSpramZeroEqual_generator_normalize N (1:ℕ) 0 2 hN
  simp only [Int.ofNat_one] at heq
  rw [heq]
  exact busExpandEqualBool_sem_value N (by omega) q 64 T t hq ht #[src] v hvw
    (by simpa using hx)

/-- One bank address port is the MSB-first field of the actual replicated
address word. The input's raw bits are not silently masked. -/
theorem busSpramZeroDebusAddr_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t q : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hR : 0<busSpramZeroReplications p word)
    (hdepth : 2≤p.depth)
    (htree : 0<(if p.addrRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.addrRegister then p.fanLatency else 0,false,
        p.addrImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hw : ty.w=busSpramZeroAddrWidth p)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hq : q<busSpramZeroReplications p word) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroDebusAddr p word ins T) (q+1))[t]?.getD none =
      some ⟨{w:=busSpramZeroAddrWidth p,arith:=.unsigned,bp:=0},
        field (List.replicate (busSpramZeroReplications p word)
          (busSpramZeroAddrWidth p))
          (replicatedBits (busSpramZeroReplications p word) ty.w
            (delayed (if p.addrRegister then p.fanLatency else 0) 0 x t)) q⟩ := by
  let R := busSpramZeroReplications p word
  let W := busSpramZeroAddrWidth p
  let src := busSpramZeroPort T (busSpramZeroRepAddr p word ins T) 1
  let v : TV := ⟨{w:=R*ty.w},replicatedBits R ty.w
    (delayed (if p.addrRegister then p.fanLatency else 0) 0 x t)⟩
  have hsrc : src[t]?.getD none=some v :=
    busSpramZeroRepAddr_value p word ins T t ty x hR htree hx ht
  have hW : 0<W := by
    simp [W,busSpramZeroAddrWidth,show ¬p.depth≤1 by omega]
  have hvw : v.ty.w=R*W := by
    change R*ty.w=R*busSpramZeroAddrWidth p
    rw [hw]
  have h := busSpramZeroEqual_unsigned_value R W hR hW ins T t q src v hq ht hvw hsrc
  rw [busSpramZeroPort_sample _ T q t]
  simpa [busSpramZeroDebusAddr,busSpramZeroRun,busSpramZeroPrim,R,W,src,v,hw]
    using h

/-- One write-enable port from the actual replicated Boolean splitter. -/
theorem busSpramZeroDebusWe_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t q : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0<(if p.weRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.weRegister then p.fanLatency else 0,false,
        p.weImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hw : ty.w=1)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hq : q<busSpramZeroReplications p word) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroDebusWe p word ins T) (q+1))[t]?.getD none =
      some ⟨{w:=1,bool:=true},
        replicatedBits (busSpramZeroReplications p word) ty.w
          (delayed (if p.weRegister then p.fanLatency else 0) 0 x t) /
          2^(busSpramZeroReplications p word-1-q) % 2⟩ := by
  let R := busSpramZeroReplications p word
  let src := busSpramZeroPort T (busSpramZeroRepWe p word ins T) 1
  let v : TV := ⟨{w:=R*ty.w},replicatedBits R ty.w
    (delayed (if p.weRegister then p.fanLatency else 0) 0 x t)⟩
  have hsrc : src[t]?.getD none=some v :=
    busSpramZeroRepWe_value p word ins T t ty x hR htree hx ht
  have hvw : v.ty.w=R := by change R*ty.w=R; rw [hw]; omega
  have h := busSpramZeroEqual_bool_value R hR ins T t q src v hq ht hvw hsrc
  rw [busSpramZeroPort_sample _ T q t]
  simpa [busSpramZeroDebusWe,busSpramZeroRun,busSpramZeroPrim,R,src,v]
    using h

/-- Optional enable port from the same generated Boolean splitter. -/
theorem busSpramZeroDebusEn_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t q : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0<(if p.enRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.enRegister then p.fanLatency else 0,false,
        p.enImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hw : ty.w=1)
    (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hq : q<busSpramZeroReplications p word) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroDebusEn p word ins T) (q+1))[t]?.getD none =
      some ⟨{w:=1,bool:=true},
        replicatedBits (busSpramZeroReplications p word) ty.w
          (delayed (if p.enRegister then p.fanLatency else 0) 0 x t) /
          2^(busSpramZeroReplications p word-1-q) % 2⟩ := by
  let R := busSpramZeroReplications p word
  let src := busSpramZeroPort T (busSpramZeroRepEn p word ins T) 1
  let v : TV := ⟨{w:=R*ty.w},replicatedBits R ty.w
    (delayed (if p.enRegister then p.fanLatency else 0) 0 x t)⟩
  have hsrc : src[t]?.getD none=some v :=
    busSpramZeroRepEn_value p word ins T t ty x hR htree hx ht
  have hvw : v.ty.w=R := by change R*ty.w=R; rw [hw]; omega
  have h := busSpramZeroEqual_bool_value R hR ins T t q src v hq ht hvw hsrc
  rw [busSpramZeroPort_sample _ T q t]
  simpa [busSpramZeroDebusEn,busSpramZeroRun,busSpramZeroPrim,R,src,v]
    using h

/-- The source's optional input register retains the data type and gates on
current input presence at every cycle. A fixed present prefix has exact delay. -/
theorem busSpramZeroDdin_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroDdin p word ins T) 1)[t]?.getD none =
      some ⟨ty,delayed (if p.dinRegister then p.fanLatency else 0) 0 x t⟩ := by
  let L := if p.dinRegister then p.fanLatency else 0
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (.delay L (p.dinImplementation != "core"))
    [busSpramZeroInput ins T 2])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩
  by_cases hL : L≤t
  · simp [runBlockStreams,show t<T+1 by omega,hL,
      busSpramZeroInput_sample ins T 2 t ht,
      busSpramZeroInput_sample ins T 2 (t-L) (by omega),
      hx t ht,hx (t-L) (by omega),delayed]
  · simp [runBlockStreams,show t<T+1 by omega,hL,
      busSpramZeroInput_sample ins T 2 t ht,hx t ht,delayed]

def busSpramZeroDataLanes (p : BusSinglePortRamZeroP) (word : ℕ) :
    List BusExpandLane :=
  (busSpramBankWidths (busSpramZeroBits p) word).map fun w => ⟨w,0,false⟩

theorem busSpramZeroDataParams (p : BusSinglePortRamZeroP) (word : ℕ)
    (hw : 0<word) :
    (⟨false,0,(busSpramBankWidths (busSpramZeroBits p) word).map Int.ofNat,
      List.replicate (busSpramZeroCount p word) 0,
      List.replicate (busSpramZeroCount p word) 0⟩ : BusExpandP) =
    busExpandParams (busSpramZeroDataLanes p word) := by
  have hl := busSpramBankWidths_length (busSpramZeroBits p) word hw
  simp [busExpandParams,busSpramZeroDataLanes,busSpramZeroCount,hl,
    List.map_map,Function.comp_def]

/-- The arbitrary-width data splitter uses the exact translated bank widths,
including a short most-significant bank. -/
theorem busSpramZeroDataExpand_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (hw : 0<word) (hbits : 0<busSpramZeroBits p)
    (ins : Array BszStream) (T t q : ℕ) (src : BszStream) (v : TV)
    (hq : q<(busSpramZeroDataLanes p word).length) (ht : t≤T)
    (hvw : v.ty.w=busSpramZeroBits p) (hx : src[t]?.getD none=some v) :
    ((runBlockStreams ins T (busSpramZeroDataExpand p word) [src])[q]?.bind
      (·[t]?)).getD none =
      some ⟨((busSpramZeroDataLanes p word)[q]'hq).ty,
        field (busExpandWidths (busSpramZeroDataLanes p word)) v.bits q⟩ := by
  let lanes := busSpramZeroDataLanes p word
  let N := busSpramZeroCount p word
  let ws := (busSpramBankWidths (busSpramZeroBits p) word).map Int.ofNat
  have hlen : lanes.length=N := by
    simp only [lanes,busSpramZeroDataLanes,List.length_map,N,busSpramZeroCount]
    exact busSpramBankWidths_length (busSpramZeroBits p) word hw
  have hqN : q<N := by
    change q<lanes.length at hq
    simpa [hlen] using hq
  have hrun :
      ((runBlockStreams ins T (busSpramZeroDataExpand p word) [src])[q]?.bind
        (·[t]?)).getD none =
      ((Netlist.sem 64 (busExpand (busExpandParams lanes)) #[src] T)[q]?.bind
        (·[t]?)).getD none := by
    have h := run_lib_sample ins T "casper_library_flow_control/bus_expand"
      ([("mode","divisions of arbitrary size"),("outputWidth",mat2str ws),
        ("outputBinaryPt",mat2str (List.replicate N (0:ℤ))),
        ("outputArithmeticType",mat2str (List.replicate N (0:ℤ)))] ++
        busSpramZeroFormatParams) 1 N
      (Netlist.sem 64 (busExpand ⟨false,0,ws,
        List.replicate N 0,List.replicate N 0⟩)) [src] q t hqN
    have h0 :
        ((runBlockStreams ins T (busSpramZeroDataExpand p word) [src])[q]?.bind
          (·[t]?)).getD none =
        ((Netlist.sem 64 (busExpand ⟨false,0,ws,
          List.replicate N 0,List.replicate N 0⟩) #[src] T)[q]?.bind
          (·[t]?)).getD none := by
      simpa [busSpramZeroDataExpand,N,ws] using h
    rw [busSpramZeroDataParams p word hw] at h0
    exact h0
  rw [hrun]
  have hn : 0<lanes.length := by
    rw [hlen]
    exact busSpramBankCount_positive (busSpramZeroBits p) word hbits hw
  have hval : ∀ a∈lanes, a.Valid := by
    intro a ha
    obtain ⟨w',hwm,rfl⟩ := List.mem_map.mp ha
    change 0<w' ∧ (0:ℤ)≤w'
    exact ⟨busSpramBankWidths_positive (busSpramZeroBits p) word hw w' hwm,
      by exact_mod_cast Nat.zero_le w'⟩
  have hwidth : v.ty.w=(busExpandWidths lanes).sum := by
    simpa [lanes,busSpramZeroDataLanes,busExpandWidths,List.map_map,
      Function.comp_def,busSpramBankWidths_sum] using hvw
  exact busExpand_sem_value lanes hn hval q 64 T t hq ht #[src] v hwidth
    (by simpa using hx)

/-- Each physical RAM data input is the source's MSB-first bank field after
the optional input register, including the short leading bank. -/
theorem busSpramZeroDebusDin_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (hw : 0<word) (hbits : 0<busSpramZeroBits p)
    (ins : Array BszStream) (T t q : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hq : q<(busSpramZeroDataLanes p word).length) (ht : t≤T)
    (hvw : ty.w=busSpramZeroBits p)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    (busSpramZeroPort T (busSpramZeroDebusDin p word ins T) (q+1))[t]?.getD none =
      some ⟨((busSpramZeroDataLanes p word)[q]'hq).ty,
        field (busExpandWidths (busSpramZeroDataLanes p word))
          (delayed (if p.dinRegister then p.fanLatency else 0) 0 x t) q⟩ := by
  let src := busSpramZeroPort T (busSpramZeroDdin p word ins T) 1
  let v : TV := ⟨ty,delayed (if p.dinRegister then p.fanLatency else 0) 0 x t⟩
  have hsrc : src[t]?.getD none=some v :=
    busSpramZeroDdin_value p word ins T t ty x hx ht
  have h := busSpramZeroDataExpand_value p word hw hbits ins T t q src v hq ht hvw hsrc
  rw [busSpramZeroPort_sample _ T q t]
  simpa [busSpramZeroDebusDin,busSpramZeroRun,busSpramZeroPrim,src,v]
    using h

/-- The first input of each actual RAM bank is the modulo-selected address
field. This states the raw packed-bit behavior without assuming fitted bits. -/
theorem busSpramZeroBram_addr_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t i : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hdepth : 2≤p.depth)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0<(if p.addrRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.addrRegister then p.fanLatency else 0,false,
        p.addrImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hw : ty.w=busSpramZeroAddrWidth p)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (ht : t≤T) :
    ((busSpramZeroBramInputs p word ins T i)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroAddrWidth p,bp:=0},
        field (List.replicate (busSpramZeroReplications p word)
          (busSpramZeroAddrWidth p))
          (replicatedBits (busSpramZeroReplications p word) ty.w
            (delayed (if p.addrRegister then p.fanLatency else 0) 0 x t))
          (i%busSpramZeroReplications p word)⟩ := by
  have hq : i%busSpramZeroReplications p word <
      busSpramZeroReplications p word := Nat.mod_lt _ hR
  have h := busSpramZeroDebusAddr_value p word ins T t
    (i%busSpramZeroReplications p word) ty x hR hdepth htree hw hx hq ht
  simpa [busSpramZeroBramInputs,busSpramZeroControlPort] using h

/-- The second input of each RAM bank is its own MSB-first data field. -/
theorem busSpramZeroBram_din_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (hw : 0<word) (hbits : 0<busSpramZeroBits p)
    (ins : Array BszStream) (T t i : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hi : i<busSpramZeroCount p word) (ht : t≤T)
    (hvw : ty.w=busSpramZeroBits p)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) :
    ((busSpramZeroBramInputs p word ins T i)[1]?.bind (·[t]?)).getD none =
      some ⟨((busSpramZeroDataLanes p word)[i]'(by
          simpa [busSpramZeroDataLanes,busSpramZeroCount,
            busSpramBankWidths_length (busSpramZeroBits p) word hw] using hi)).ty,
        field (busExpandWidths (busSpramZeroDataLanes p word))
          (delayed (if p.dinRegister then p.fanLatency else 0) 0 x t) i⟩ := by
  have hlen : (busSpramZeroDataLanes p word).length=busSpramZeroCount p word := by
    simp [busSpramZeroDataLanes,busSpramZeroCount,
      busSpramBankWidths_length (busSpramZeroBits p) word hw]
  have hi' : i<(busSpramZeroDataLanes p word).length := by omega
  have h := busSpramZeroDebusDin_value p word hw hbits ins T t i ty x hi' ht hvw hx
  simpa [busSpramZeroBramInputs] using h

/-- The third input of each RAM bank is the modulo-selected Boolean write
enable, including the source's raw-bit replication behavior. -/
theorem busSpramZeroBram_we_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t i : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0<(if p.weRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.weRegister then p.fanLatency else 0,false,
        p.weImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hw : ty.w=1)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (ht : t≤T) :
    ((busSpramZeroBramInputs p word ins T i)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},
        replicatedBits (busSpramZeroReplications p word) ty.w
          (delayed (if p.weRegister then p.fanLatency else 0) 0 x t) /
          2^(busSpramZeroReplications p word-1-(i%busSpramZeroReplications p word)) % 2⟩ := by
  have hq : i%busSpramZeroReplications p word <
      busSpramZeroReplications p word := Nat.mod_lt _ hR
  have h := busSpramZeroDebusWe_value p word ins T t
    (i%busSpramZeroReplications p word) ty x hR htree hw hx hq ht
  simpa [busSpramZeroBramInputs,busSpramZeroControlPort] using h

/-- In asynchronous mode the fourth bank input is the modulo-selected
Boolean read enable. -/
theorem busSpramZeroBram_en_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t i : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (ha : p.async=true)
    (hR : 0<busSpramZeroReplications p word)
    (htree : 0<(if p.enRegister then p.fanLatency else 0) →
      (⟨busSpramZeroReplications p word,
        if p.enRegister then p.fanLatency else 0,false,
        p.enImplementation="behavioral"⟩ : BusReplicateP).TreeValid)
    (hw : ty.w=1)
    (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (ht : t≤T) :
    ((busSpramZeroBramInputs p word ins T i)[3]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},
        replicatedBits (busSpramZeroReplications p word) ty.w
          (delayed (if p.enRegister then p.fanLatency else 0) 0 x t) /
          2^(busSpramZeroReplications p word-1-(i%busSpramZeroReplications p word)) % 2⟩ := by
  have hq : i%busSpramZeroReplications p word <
      busSpramZeroReplications p word := Nat.mod_lt _ hR
  have h := busSpramZeroDebusEn_value p word ins T t
    (i%busSpramZeroReplications p word) ty x hR htree hw hx hq ht
  simpa [busSpramZeroBramInputs,busSpramZeroControlPort,ha] using h


end Casper.Blocks
