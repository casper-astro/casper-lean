/- Synchronous circular-delay specialization of the actual banked RAM. -/
import CasperLean.Blocks.BusSinglePortRamZeroFieldValues
import CasperLean.Blocks.BusSinglePortRamZeroRingCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The generated address splitter has enough bits for every in-depth cyclic
address. The source uses `log2 (depth-1)+1`, including power-of-two depths. -/
theorem busSpramZeroAddrWidth_capacity (p : BusSinglePortRamZeroP)
    (hd : 2≤p.depth) : p.depth≤2^busSpramZeroAddrWidth p := by
  have hh := Nat.lt_pow_succ_log_self (by omega : 1<2) (p.depth-1)
  have hsum : p.depth-1+1=p.depth := by omega
  simp [busSpramZeroAddrWidth,show ¬p.depth≤1 by omega,
    Nat.log2_eq_log_two] at *
  omega

private theorem bsz_replicated_bool (R q b : ℕ) (hq : q<R)
    (hb : b<2) :
    replicatedBits R 1 b / 2^(R-1-q) % 2 = b := by
  have h := replicatedBits_field R 1 b q (by simpa using hb) hq
  simpa [Casper.field,List.drop_replicate,List.sum_replicate,
    List.getD,List.getElem?_replicate,hq,show R-(q+1)=R-1-q by omega]
    using h

private theorem bsz_field_delayed (ws : List ℕ) (F s i : ℕ)
    (x : ℕ → ℕ) :
    Casper.field ws (delayed F 0 x s) i =
      delayed F 0 (fun u => Casper.field ws (x u) i) s := by
  by_cases hf : F ≤ s <;> simp [delayed,hf,Casper.field]

private theorem bsz_delayed_congr (F T s : ℕ) (x y : ℕ → ℕ)
    (hxy : ∀ u≤T, x u=y u) (hs : s≤T) :
    delayed F 0 x s=delayed F 0 y s :=
  delayed_congr 0 (fun u hu => hxy u (by omega))

/-- Every bank sees the registered free-running cyclic address. -/
theorem busSpramZeroRing_addr_input (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hreg : p.addrRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth) (hs : s≤T) :
    spramInput (busSpramZeroBankInputArray p word ins T i) 0 s =
      some ⟨{w:=busSpramZeroAddrWidth p,arith:=.unsigned,bp:=0},
        delayed p.fanLatency 0 (fun u => u%p.depth) s⟩ := by
  let R := busSpramZeroReplications p word
  let W := busSpramZeroAddrWidth p
  have hR : 0<R := busSpramZeroReplications_pos p h.legal word h.selectedWord
  have hq : i%R<R := Nat.mod_lt _ hR
  have heq : delayed p.fanLatency 0 h.addr s =
      delayed p.fanLatency 0 (fun u => u%p.depth) s :=
    bsz_delayed_congr p.fanLatency T s h.addr (fun u => u%p.depth) haddr hs
  have hcap := busSpramZeroAddrWidth_capacity p h.legal.depth
  have hdepth : 0<p.depth := by have hh := h.legal.depth; omega
  have hfit : delayed p.fanLatency 0 (fun u => u%p.depth) s < 2^W := by
    by_cases hf : p.fanLatency ≤ s
    · simp only [delayed,hf,↓reduceIte]
      exact lt_of_lt_of_le (Nat.mod_lt _ hdepth) hcap
    · simp [delayed,hf]
  have hfield := replicatedBits_field R W
    (delayed p.fanLatency 0 (fun u => u%p.depth) s) (i%R) hfit hq
  rw [busSpramZeroBank_addr_input p word ins T i s h hs]
  simpa [busSpramZeroBankAddr,R,W,hreg,h.addrWidth,heq] using hfield

/-- The data splitter commutes with the common fanout register at every bank. -/
theorem busSpramZeroRing_data_input (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (hreg : p.dinRegister=true)
    (hs : s≤T) :
    spramInput (busSpramZeroBankInputArray p word ins T i) 1 s =
      some ⟨(busSpramZeroBankData p word ins T i 0 h hi).ty,
        delayed p.fanLatency 0
          (fun u => Casper.field (busExpandWidths (busSpramZeroDataLanes p word))
            (h.data u) i) s⟩ := by
  rw [busSpramZeroBank_data_input p word ins T i s h hi hs]
  simp [busSpramZeroBankData,hreg,bsz_field_delayed]

/-- A constant high write input is zero during the common front register,
then high in every bank. -/
theorem busSpramZeroRing_we_input (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hreg : p.weRegister=true)
    (hwe : ∀ u≤T, h.we u=1) (hs : s≤T) :
    spramInput (busSpramZeroBankInputArray p word ins T i) 2 s =
      some ⟨{w:=1,bool:=true},delayed p.fanLatency 0 (fun _ => 1) s⟩ := by
  let R := busSpramZeroReplications p word
  have hR : 0<R := busSpramZeroReplications_pos p h.legal word h.selectedWord
  have hq : i%R<R := Nat.mod_lt _ hR
  have heq : delayed p.fanLatency 0 h.we s =
      delayed p.fanLatency 0 (fun _ => 1) s :=
    bsz_delayed_congr p.fanLatency T s h.we (fun _ => 1) hwe hs
  have hfit : delayed p.fanLatency 0 (fun _ : ℕ => 1) s < 2 := by
    by_cases hf : p.fanLatency ≤ s <;> simp [delayed,hf]
  have hb := bsz_replicated_bool R (i%R)
    (delayed p.fanLatency 0 (fun _ : ℕ => 1) s) hq hfit
  rw [busSpramZeroBank_we_input p word ins T i s h hs]
  simpa [busSpramZeroBankWe,R,hreg,h.weWidth,heq] using hb

/-- Each actual generated RAM bank is a circular delay of its own MSB-first
field. The common front register contributes `fanLatency` and the RAM read
pipeline contributes `bramLatency` after the `depth`-word ring. -/
theorem busSpramZeroRing_bank_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (ht : t≤T)
    (hsync : p.async=false)
    (haReg : p.addrRegister=true) (hdReg : p.dinRegister=true)
    (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth)
    (hwe : ∀ u≤T, h.we u=1) :
    (busSpramZeroPort T (busSpramZeroBram p word ins T i) 1)[t]?.getD none =
      some ⟨(busSpramZeroBankData p word ins T i 0 h hi).ty,
        delayed (p.depth+p.fanLatency+p.bramLatency) 0
          (fun u => Casper.field (busExpandWidths (busSpramZeroDataLanes p word))
            (h.data u) i) t⟩ := by
  let src := busSpramZeroBankInputArray p word ins T i
  let x : ℕ → ℕ := fun u => Casper.field
    (busExpandWidths (busSpramZeroDataLanes p word)) (h.data u) i
  let ty := (busSpramZeroBankData p word ins T i 0 h hi).ty
  have hdepth : 0<p.depth := by have hh := h.legal.depth; omega
  have haddr' : ∀ s≤T, (src[0]?.bind (·[s]?)).getD none =
      some ⟨{w:=busSpramZeroAddrWidth p,arith:=.unsigned,bp:=0},
        delayed p.fanLatency 0 (fun u => u%p.depth) s⟩ := by
    intro s hs
    simpa [src,spramInput_eq_sample] using
      busSpramZeroRing_addr_input p word ins T i s h haReg haddr hs
  have hdata' : ∀ s≤T, (src[1]?.bind (·[s]?)).getD none =
      some ⟨ty,delayed p.fanLatency 0 x s⟩ := by
    intro s hs
    simpa [src,x,ty,spramInput_eq_sample] using
      busSpramZeroRing_data_input p word ins T i s h hi hdReg hs
  have hwe' : ∀ s≤T, (src[2]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},delayed p.fanLatency 0 (fun _ => 1) s⟩ := by
    intro s hs
    simpa [src,spramInput_eq_sample] using
      busSpramZeroRing_we_input p word ins T i s h hwReg hwe hs
  have hc := spramSem_sync_ring_delayed_value p.depth p.fanLatency
    p.bramLatency T t hdepth src x {w:=busSpramZeroAddrWidth p,arith:=.unsigned,bp:=0}
    ty {w:=1,bool:=true} haddr' hdata' hwe' ht
  rw [spramSem_trace_value p.depth p.bramLatency T t false src ht] at hc
  have htrace := busSpramZeroBank_trace p word ins T i t ht
  simp only [busSpramZeroBankState,hsync] at htrace
  simpa [src,x,ty] using htrace.trans hc

theorem busSpramZeroRing_bank_read (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (ht : t≤T)
    (hsync : p.async=false)
    (haReg : p.addrRegister=true) (hdReg : p.dinRegister=true)
    (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth)
    (hwe : ∀ u≤T, h.we u=1) :
    busSpramZeroBankRead p word ins T i t h hi =
      delayed (p.depth+p.fanLatency+p.bramLatency) 0
        (fun u => Casper.field (busExpandWidths (busSpramZeroDataLanes p word))
          (h.data u) i) t := by
  have hbase := busSpramZeroBank_output_value p word ins T i t h hi ht
  have hring := busSpramZeroRing_bank_value p word ins T i t h hi ht hsync
    haReg hdReg hwReg haddr hwe
  have heq := hbase.symm.trans hring
  exact congrArg TV.bits (Option.some.inj heq)

private theorem bsz_fields_range (ws : List ℕ) (z : ℕ) :
    (List.range ws.length).map (fun i => (Casper.field ws z i,ws.getD i 0)) =
      Casper.busFields ws z := by
  apply List.ext_getElem
  · simp [Casper.busFields]
  · intro i hi hi'
    simp only [List.length_map,List.length_range] at hi
    simp [Casper.busFields,List.getElem?_eq_getElem hi]

/-- The actual generated packed data is exactly the low declared input bits
delayed by one complete RAM tour plus both source pipeline latencies. No input
fit assumption is needed: the bus_expand splitter performs the low-bit mask. -/
theorem busSpramZeroRing_sem_data (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t fuel : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (ht : t≤T)
    (hsync : p.async=false)
    (haReg : p.addrRegister=true) (hdReg : p.dinRegister=true)
    (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth)
    (hwe : ∀ u≤T, h.we u=1) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroBits p},
        delayed (p.depth+p.fanLatency+p.bramLatency) 0
          (fun u => h.data u % 2^busSpramZeroBits p) t⟩ := by
  let ws := busSpramBankWidths (busSpramZeroBits p) word
  let N := busSpramZeroCount p word
  let D := p.depth+p.fanLatency+p.bramLatency
  have hw := busSpramWordSize_positive _ _ _ _ h.selectedWord
  have hlen : ws.length=N := by
    simpa [ws,N,busSpramZeroCount] using
      busSpramBankWidths_length (busSpramZeroBits p) word hw
  have hws : busExpandWidths (busSpramZeroDataLanes p word)=ws := by
    simp [busExpandWidths,busSpramZeroDataLanes,ws,List.map_map,Function.comp_def]
  have hpairs : ((List.range N).map fun i =>
      ((busSpramZeroBankWord p word ins T t h i).bits,
        (busSpramZeroBankWord p word ins T t h i).ty.w)) =
      (List.range ws.length).map (fun i =>
        (Casper.field ws (delayed D 0 h.data t) i,ws.getD i 0)) := by
    rw [hlen]
    apply List.map_congr_left
    intro i hm
    have hi : i<N := List.mem_range.mp hm
    have hread := busSpramZeroRing_bank_read p word ins T i t h
      (by simpa [N] using hi) ht hsync haReg hdReg hwReg haddr hwe
    have hwidth := busSpramZeroBankWord_width p word ins T t i h (by simpa [N] using hi)
    have hiw : i<ws.length := by omega
    have hic : i<busSpramZeroCount p word := by simpa [N] using hi
    have hbit : (busSpramZeroBankWord p word ins T t h i).bits =
        Casper.field ws (delayed D 0 h.data t) i := by
      simpa [busSpramZeroBankWord,hic,hws,D,
        bsz_field_delayed] using hread
    simp [hbit,hwidth,ws,List.getD,List.getElem?_eq_getElem hiw]
  rw [busSinglePortRamZero_sem_data_bits p word ins T t fuel h ht]
  simp only [Option.some.injEq,TV.mk.injEq,true_and]
  rw [hpairs,bsz_fields_range,Casper.concat_busFields,busSpramBankWidths_sum]
  by_cases hD : D ≤ t <;> simp [D,delayed,hD]

/-- A source data word already fitted to the declared bus width survives the
split/bank/pack route without an extra modulo. -/
theorem busSpramZeroRing_sem_data_fitted (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t fuel : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (ht : t≤T) (hsync : p.async=false)
    (haReg : p.addrRegister=true) (hdReg : p.dinRegister=true)
    (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth)
    (hwe : ∀ u≤T, h.we u=1)
    (hfit : ∀ u≤T, h.data u<2^busSpramZeroBits p) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroBits p},
        delayed (p.depth+p.fanLatency+p.bramLatency) 0 h.data t⟩ := by
  have hmain := busSpramZeroRing_sem_data p word ins T t fuel h ht hsync
    haReg hdReg hwReg haddr hwe
  have hmod : delayed (p.depth+p.fanLatency+p.bramLatency) 0
      (fun u => h.data u % 2^busSpramZeroBits p) t =
      delayed (p.depth+p.fanLatency+p.bramLatency) 0 h.data t := by
    apply delayed_congr 0
    intro u hu
    exact Nat.mod_eq_of_lt (hfit u (by omega))
  simpa [hmod] using hmain

/-- The entire declared data bus starts at zero until one complete memory
tour and both source pipeline latencies have elapsed. -/
theorem busSpramZeroRing_sem_startup (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t fuel : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (ht : t≤T) (hsync : p.async=false)
    (haReg : p.addrRegister=true) (hdReg : p.dinRegister=true)
    (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth)
    (hwe : ∀ u≤T, h.we u=1)
    (hstart : t<p.depth+p.fanLatency+p.bramLatency) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroBits p},0⟩ := by
  simpa [delayed_of_lt 0 _ hstart] using
    busSpramZeroRing_sem_data p word ins T t fuel h ht hsync
      haReg hdReg hwReg haddr hwe

/-- The FFT-stage power-of-two depth form, with its source depth explicit. -/
theorem busSpramZeroRing_sem_data_pow2 (p : BusSinglePortRamZeroP) (word k : ℕ)
    (ins : Array BszStream) (T t fuel : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (ht : t≤T) (hpow : p.depth=2^k) (hsync : p.async=false)
    (haReg : p.addrRegister=true) (hdReg : p.dinRegister=true)
    (hwReg : p.weRegister=true)
    (haddr : ∀ u≤T, h.addr u=u%p.depth)
    (hwe : ∀ u≤T, h.we u=1) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroBits p},
        delayed (2^k+p.fanLatency+p.bramLatency) 0
          (fun u => h.data u % 2^busSpramZeroBits p) t⟩ := by
  simpa [hpow] using busSpramZeroRing_sem_data p word ins T t fuel h ht hsync
    haReg hdReg hwReg haddr hwe


end Casper.Blocks
