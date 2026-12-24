/- Physical-input read-before-write values of the zero-initialized banked RAM. -/
import CasperLean.Blocks.BusSinglePortRamZeroBankTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Fixed typed input samples on the finite interval used by the actual runner.
All four source register switches and the Float-derived replication validity
remain explicit. The enable input is required only in asynchronous mode. -/
structure BusSpramZeroTypedPrefix (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) where
  legal : BusSpramZeroValid p
  selectedWord : busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization=some word
  addrTy : Ty
  dataTy : Ty
  weTy : Ty
  enTy : Ty
  addr : ℕ → ℕ
  data : ℕ → ℕ
  we : ℕ → ℕ
  en : ℕ → ℕ
  addrWidth : addrTy.w=busSpramZeroAddrWidth p
  dataWidth : dataTy.w=busSpramZeroBits p
  weWidth : weTy.w=1
  enWidth : enTy.w=1
  addrPresent : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨addrTy,addr s⟩
  dataPresent : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨dataTy,data s⟩
  wePresent : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨weTy,we s⟩
  enPresent : p.async=true →
    ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some ⟨enTy,en s⟩
  addrTree : 0<(if p.addrRegister then p.fanLatency else 0) →
    (⟨busSpramZeroReplications p word,
      if p.addrRegister then p.fanLatency else 0,false,
      p.addrImplementation="behavioral"⟩ : BusReplicateP).TreeValid
  weTree : 0<(if p.weRegister then p.fanLatency else 0) →
    (⟨busSpramZeroReplications p word,
      if p.weRegister then p.fanLatency else 0,false,
      p.weImplementation="behavioral"⟩ : BusReplicateP).TreeValid
  enTree : 0<(if p.enRegister then p.fanLatency else 0) →
    (⟨busSpramZeroReplications p word,
      if p.enRegister then p.fanLatency else 0,false,
      p.enImplementation="behavioral"⟩ : BusReplicateP).TreeValid

def busSpramZeroBankAddr (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T) : TV :=
  ⟨{w:=busSpramZeroAddrWidth p,arith:=.unsigned,bp:=0},
    field (List.replicate (busSpramZeroReplications p word) (busSpramZeroAddrWidth p))
      (replicatedBits (busSpramZeroReplications p word) h.addrTy.w
        (delayed (if p.addrRegister then p.fanLatency else 0) 0 h.addr s))
      (i%busSpramZeroReplications p word)⟩

def busSpramZeroBankData (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) : TV :=
  ⟨((busSpramZeroDataLanes p word)[i]'(by
      simpa [busSpramZeroDataLanes,busSpramZeroCount,
        busSpramBankWidths_length (busSpramZeroBits p) word
          (busSpramWordSize_positive _ _ _ _ h.selectedWord)] using hi)).ty,
    field (busExpandWidths (busSpramZeroDataLanes p word))
      (delayed (if p.dinRegister then p.fanLatency else 0) 0 h.data s) i⟩

def busSpramZeroBankWe (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T) : TV :=
  ⟨{w:=1,bool:=true},
    replicatedBits (busSpramZeroReplications p word) h.weTy.w
      (delayed (if p.weRegister then p.fanLatency else 0) 0 h.we s) /
      2^(busSpramZeroReplications p word-1-(i%busSpramZeroReplications p word)) % 2⟩

def busSpramZeroBankEn (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T) : TV :=
  ⟨{w:=1,bool:=true},
    replicatedBits (busSpramZeroReplications p word) h.enTy.w
      (delayed (if p.enRegister then p.fanLatency else 0) 0 h.en s) /
      2^(busSpramZeroReplications p word-1-(i%busSpramZeroReplications p word)) % 2⟩

/-- The data type latched by the scalar RAM at cycle zero is exactly this
bank's bus_expand output type, even if the data register has positive latency. -/
theorem busSpramZeroBank_initialTy (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) :
    spramInitialTy (busSpramZeroBankInputArray p word ins T i) =
      (busSpramZeroBankData p word ins T i 0 h hi).ty := by
  have hw := busSpramWordSize_positive _ _ _ _ h.selectedWord
  have hbits := busSpramZeroValid_bits p h.legal
  have hi' : i<(busSpramZeroDataLanes p word).length := by
    simpa [busSpramZeroDataLanes,busSpramZeroCount,
      busSpramBankWidths_length (busSpramZeroBits p) word hw] using hi
  have hd := busSpramZeroBram_din_value p word hw hbits ins T 0 i h.dataTy h.data
    hi (by omega) h.dataWidth h.dataPresent
  unfold spramInitialTy
  rw [spramInput_eq_sample]
  simp only [busSpramZeroBankInputArray,List.getElem?_toArray]
  rw [hd]
  rfl

theorem busSpramZeroBank_addr_input (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hs : s≤T) :
    spramInput (busSpramZeroBankInputArray p word ins T i) 0 s =
      some (busSpramZeroBankAddr p word ins T i s h) := by
  have hR := busSpramZeroReplications_pos p h.legal word h.selectedWord
  have ha := busSpramZeroBram_addr_value p word ins T s i h.addrTy h.addr
    h.legal.depth hR h.addrTree h.addrWidth h.addrPresent hs
  rw [spramInput_eq_sample]
  simpa [busSpramZeroBankInputArray,busSpramZeroBankAddr] using ha

theorem busSpramZeroBank_data_input (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (hs : s≤T) :
    spramInput (busSpramZeroBankInputArray p word ins T i) 1 s =
      some (busSpramZeroBankData p word ins T i s h hi) := by
  have hw := busSpramWordSize_positive _ _ _ _ h.selectedWord
  have hb := busSpramZeroValid_bits p h.legal
  have hd := busSpramZeroBram_din_value p word hw hb ins T s i h.dataTy h.data
    hi hs h.dataWidth h.dataPresent
  rw [spramInput_eq_sample]
  simpa [busSpramZeroBankInputArray,busSpramZeroBankData] using hd

theorem busSpramZeroBank_we_input (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hs : s≤T) :
    spramInput (busSpramZeroBankInputArray p word ins T i) 2 s =
      some (busSpramZeroBankWe p word ins T i s h) := by
  have hR := busSpramZeroReplications_pos p h.legal word h.selectedWord
  have he := busSpramZeroBram_we_value p word ins T s i h.weTy h.we
    hR h.weTree h.weWidth h.wePresent hs
  rw [spramInput_eq_sample]
  simpa [busSpramZeroBankInputArray,busSpramZeroBankWe] using he

theorem busSpramZeroBank_en_input (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (ha : p.async=true) (hs : s≤T) :
    spramInput (busSpramZeroBankInputArray p word ins T i) 3 s =
      some (busSpramZeroBankEn p word ins T i s h) := by
  have hR := busSpramZeroReplications_pos p h.legal word h.selectedWord
  have he := busSpramZeroBram_en_value p word ins T s i h.enTy h.en
    ha hR h.enTree h.enWidth (h.enPresent ha) hs
  rw [spramInput_eq_sample]
  simpa [busSpramZeroBankInputArray,busSpramZeroBankEn,ha] using he

/-- Physical-input memory recurrence. The old word is read before a write to
the same address. A disabled asynchronous cycle preserves both memory and held
read; the source's raw control bits decide enable by nonzero comparison. -/
def busSpramZeroBankValueState (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) : ℕ → Array ℕ × ℕ
  | 0 => (Array.replicate p.depth 0,0)
  | s+1 =>
    let st := busSpramZeroBankValueState p word ins T i h hi s
    let a := busSpramZeroBankAddr p word ins T i s h
    let d := busSpramZeroBankData p word ins T i s h hi
    let we := busSpramZeroBankWe p word ins T i s h
    let en := busSpramZeroBankEn p word ins T i s h
    let enabled := !p.async || en.bits != 0
    let ix := a.bits % p.depth
    if enabled then
      (if we.bits != 0 then st.1.set! ix d.bits else st.1,
       st.1.getD ix 0)
    else st

/-- The actual scalar `spramSem` state equals the explicit physical-input
recurrence on every observed finite prefix. This includes the latched bank type. -/
theorem busSpramZeroBank_state_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i n : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (hn : n≤T+1) :
    busSpramZeroBankState p word ins T i n =
      ((busSpramZeroBankValueState p word ins T i h hi n).1,
       some ⟨(busSpramZeroBankData p word ins T i 0 h hi).ty,
         (busSpramZeroBankValueState p word ins T i h hi n).2⟩) := by
  induction n with
  | zero =>
    simp [busSpramZeroBankState,busSpramZeroBankValueState,spramState,
      busSpramZeroBank_initialTy p word ins T i h hi]
  | succ s ih =>
    have hs : s≤T := by omega
    have hprev := ih (by omega)
    have ha := busSpramZeroBank_addr_input p word ins T i s h hs
    have hd := busSpramZeroBank_data_input p word ins T i s h hi hs
    have hw := busSpramZeroBank_we_input p word ins T i s h hs
    have hty := busSpramZeroBank_initialTy p word ins T i h hi
    change spramAdvance p.depth p.async (busSpramZeroBankInputArray p word ins T i)
      s (busSpramZeroBankState p word ins T i s) = _
    rw [hprev]
    unfold spramAdvance spramEnabled
    rw [ha,hd,hw,hty]
    cases hasync : p.async
    · simp [hasync,busSpramZeroBankValueState]
    · have he := busSpramZeroBank_en_input p word ins T i s h hasync hs
      rw [he]
      by_cases hz : (busSpramZeroBankEn p word ins T i s h).bits=0 <;>
        simp [hasync,busSpramZeroBankValueState,hz]

/-- Exact bit read produced by one bank after its scalar RAM pipeline. -/
def busSpramZeroBankRead (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) : ℕ :=
  servicedOutput p.bramLatency 0
    (fun s => (busSpramZeroBankValueState p word ins T i h hi (s+1)).2)
    (fun s => !p.async || (busSpramZeroBankEn p word ins T i s h).bits != 0) t

private theorem bsz_serviced_typed (ty : Ty) (L t : ℕ) (x : ℕ → ℕ) (go : ℕ → Bool) :
    servicedOutput L (some ⟨ty,0⟩) (fun s => some (⟨ty,x s⟩ : TV)) go t =
      some ⟨ty,servicedOutput L 0 x go t⟩ := by
  induction t generalizing L with
  | zero => cases L <;> rfl
  | succ t ih =>
    cases L with
    | zero => rfl
    | succ L =>
      rw [servicedOutput_succ_time, servicedOutput_succ_time]
      split <;> apply ih

/-- Every bank output is present under a typed physical input prefix. The
bit value is obtained from the exact zero-initialized read-before-write state. -/
theorem busSpramZeroBank_output_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroBram p word ins T i) 1)[t]?.getD none =
      some ⟨(busSpramZeroBankData p word ins T i 0 h hi).ty,
        busSpramZeroBankRead p word ins T i t h hi⟩ := by
  rw [busSpramZeroBank_trace p word ins T i t ht]
  rw [busSpramZeroBank_initialTy p word ins T i h hi]
  unfold busSpramZeroBankRead
  rw [← bsz_serviced_typed]
  apply servicedOutput_congr
  · intro s hs
    rw [busSpramZeroBank_state_value p word ins T i (s+1) h hi (by omega)]
  · intro s hs
    unfold spramEnabled
    cases ha : p.async
    · rfl
    · rw [busSpramZeroBank_en_input p word ins T i s h ha (by omega)]

end Casper.Blocks
