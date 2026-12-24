/- Actual bank packing and physical outputs for zero-initialized bus_single_port_ram. -/
import CasperLean.Blocks.BusSinglePortRamZeroBankValues
import CasperLean.Blocks.BusCreateRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- A total typed bank-word function for the bus_create theorem. Only indices
below the actual bank count are used by the generated graph. -/
def busSpramZeroBankWord (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (i : ℕ) : TV :=
  if hi : i<busSpramZeroCount p word then
    ⟨(busSpramZeroBankData p word ins T i 0 h hi).ty,
      busSpramZeroBankRead p word ins T i t h hi⟩
  else ⟨{w:=0},0⟩

theorem busSpramZeroBankWord_sample (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t i : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroBram p word ins T i) 1)[t]?.getD none =
      some (busSpramZeroBankWord p word ins T t h i) := by
  simpa [busSpramZeroBankWord,hi] using
    busSpramZeroBank_output_value p word ins T i t h hi ht

theorem busSpramZeroBankWord_width (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t i : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) :
    (busSpramZeroBankWord p word ins T t h i).ty.w =
      (busSpramBankWidths (busSpramZeroBits p) word)[i]'(by
        simpa [busSpramZeroCount] using
          (show i<(busSpramBankWidths (busSpramZeroBits p) word).length by
            simpa [busSpramZeroCount,
              busSpramBankWidths_length (busSpramZeroBits p) word
                (busSpramWordSize_positive _ _ _ _ h.selectedWord)] using hi)) := by
  simp [busSpramZeroBankWord,hi,busSpramZeroBankData,busSpramZeroDataLanes,
    BusExpandLane.ty]

private theorem bsz_range_get_nat (xs : List ℕ) :
    (List.range xs.length).map (fun i => xs.getD i 0)=xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getD,List.getElem?_eq_getElem hj]

/-- The actual bus_create output width is the original total data width,
including when its first bank is shorter than the selected word size. -/
theorem busSpramZeroBankWords_width (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T) :
    ((List.range (busSpramZeroCount p word)).map fun i =>
      (busSpramZeroBankWord p word ins T t h i).ty.w).sum = busSpramZeroBits p := by
  let ws := busSpramBankWidths (busSpramZeroBits p) word
  let N := busSpramZeroCount p word
  have hw := busSpramWordSize_positive _ _ _ _ h.selectedWord
  have hlen : ws.length=N := by
    simpa [ws,N,busSpramZeroCount] using
      busSpramBankWidths_length (busSpramZeroBits p) word hw
  have hmap : (List.range N).map (fun i =>
      (busSpramZeroBankWord p word ins T t h i).ty.w) =
      (List.range N).map (fun i => ws.getD i 0) := by
    apply List.map_congr_left
    intro i hm
    have hi : i<N := List.mem_range.mp hm
    rw [busSpramZeroBankWord_width p word ins T t i h (by simpa [N] using hi)]
    have hiw : i<ws.length := by omega
    simp [ws,List.getD,List.getElem?_eq_getElem hiw]
  rw [hmap,←hlen,bsz_range_get_nat,busSpramBankWidths_sum]

/-- The actual nested bus_create packs every present bank read in source
MSB-first order, including the leading short bank. -/
theorem busSpramZeroBussify_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroBussify p word ins T) 1)[t]?.getD none =
      some ⟨{w:=((List.range (busSpramZeroCount p word)).map fun i =>
          (busSpramZeroBankWord p word ins T t h i).ty.w).sum},
        Casper.concat ((List.range (busSpramZeroCount p word)).map fun i =>
          ((busSpramZeroBankWord p word ins T t h i).bits,
            (busSpramZeroBankWord p word ins T t h i).ty.w))⟩ := by
  let N := busSpramZeroCount p word
  let srcs := ((List.range N).map fun i =>
    busSpramZeroPort T (busSpramZeroBram p word ins T i) 1).toArray
  have hN : 1≤N := busSpramZeroCount_pos p h.legal word h.selectedWord
  have hsrc : ∀ q<N, (srcs[q]?.bind (·[t]?)).getD none =
      some (busSpramZeroBankWord p word ins T t h q) := by
    intro q hq
    simpa [srcs,show (List.range N)[q]?=some q by simp [hq]] using
      busSpramZeroBankWord_sample p word ins T t q h hq ht
  have hpack := busCreate_sem_value N hN 64 T t srcs
    (busSpramZeroBankWord p word ins T t h) ht hsrc
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (bussifyPrim N) (srcs.toList))[0]?.bind
    (·[t]?)).getD none = _
  simp only [bussifyPrim]
  rw [run_lib_sample]
  simpa [N,srcs] using hpack
  all_goals omega

/-- Successful source semantics exposes the same packed data on physical port
one, with the original nested RAM and bus_create runners. -/
theorem busSinglePortRamZero_sem_data_value (p : BusSinglePortRamZeroP)
    (word : ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=((List.range (busSpramZeroCount p word)).map fun i =>
          (busSpramZeroBankWord p word ins T t h i).ty.w).sum},
        Casper.concat ((List.range (busSpramZeroCount p word)).map fun i =>
          ((busSpramZeroBankWord p word ins T t h i).bits,
            (busSpramZeroBankWord p word ins T t h i).ty.w))⟩ := by
  rw [busSinglePortRamZero_sem p h.legal word h.selectedWord fuel T ins]
  simpa [busSpramZeroOutputs] using busSpramZeroBussify_value p word ins T t h ht

/-- The same actual parent data output with the physical total width simplified. -/
theorem busSinglePortRamZero_sem_data_bits (p : BusSinglePortRamZeroP)
    (word : ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroBits p},
        Casper.concat ((List.range (busSpramZeroCount p word)).map fun i =>
          ((busSpramZeroBankWord p word ins T t h i).bits,
            (busSpramZeroBankWord p word ins T t h i).ty.w))⟩ := by
  simpa [busSpramZeroBankWords_width p word ins T t h] using
    busSinglePortRamZero_sem_data_value p word ins T t fuel h ht

private theorem bsz_concat_zero_of (xs : List (ℕ × ℕ))
    (h : ∀ pair∈xs, pair.1=0) : Casper.concat xs=0 := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    have hp : pair.1=0 := h pair (by simp)
    have hr : ∀ q∈rest, q.1=0 := by
      intro q hq
      exact h q (by simp [hq])
    cases pair with
    | mk b w => simp [Casper.concat] at hp ⊢; simp [hp,ih hr]

private theorem bsz_serviced_startup (L t : ℕ) (x : ℕ → ℕ) (go : ℕ → Bool)
    (ht : t < L) : servicedOutput L 0 x go t = 0 := by
  induction t generalizing L with
  | zero => cases L <;> first | omega | rfl
  | succ t ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [servicedOutput_succ_time]
      split <;> apply ih <;> omega

/-- All zero-initialized banks emit zero before the RAM read pipeline fills. -/
theorem busSinglePortRamZero_sem_data_startup (p : BusSinglePortRamZeroP)
    (word : ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T)
    (hstart : t<p.bramLatency) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=busSpramZeroBits p},0⟩ := by
  have hzero : Casper.concat ((List.range (busSpramZeroCount p word)).map fun i =>
      ((busSpramZeroBankWord p word ins T t h i).bits,
        (busSpramZeroBankWord p word ins T t h i).ty.w)) = 0 := by
    apply bsz_concat_zero_of
    intro pair hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hi' : i<busSpramZeroCount p word := List.mem_range.mp hi
    simp [busSpramZeroBankWord,hi',busSpramZeroBankRead,bsz_serviced_startup _ _ _ _ hstart]
  simpa [hzero] using busSinglePortRamZero_sem_data_bits p word ins T t fuel h ht

/-- Fixed-type finite-prefix value of an actual runner delay. The current
sample must be present even when the output is still in startup. -/
theorem busSpramZero_runDelay_value (ins : Array BszStream) (T t L : ℕ)
    (r : Bool) (src : BszStream) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, src[s]?.getD none=some ⟨ty,x s⟩) (ht : t≤T) :
    ((runBlockStreams ins T (.delay L r) [src])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  by_cases hl : L≤t
  · simp [runBlockStreams,show t<T+1 by omega,hl,hx t ht,
      hx (t-L) (by omega),delayed]
  · simp [runBlockStreams,show t<T+1 by omega,hl,hx t ht,delayed]

/-- The source valid flag uses the final replicated enable lane, including
its raw-bit truncation and optional fanout register. -/
def busSpramZeroValidBit (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T) : ℕ :=
  let R := busSpramZeroReplications p word
  replicatedBits R h.enTy.w
    (delayed (if p.enRegister then p.fanLatency else 0) 0 h.en s) /
    2^(R-1-(R-1)) % 2

theorem busSpramZeroDen_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (ha : p.async=true) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroDen p word ins T) 1)[t]?.getD none =
      some ⟨{w:=1,bool:=true},
        delayed p.bramLatency 0 (busSpramZeroValidBit p word ins T · h) t⟩ := by
  let R := busSpramZeroReplications p word
  let src := busSpramZeroPort T (busSpramZeroDebusEn p word ins T) R
  have hR : 0<R := busSpramZeroReplications_pos p h.legal word h.selectedWord
  have hq : R-1<R := by omega
  have hsrc : ∀ s≤T, src[s]?.getD none =
      some ⟨{w:=1,bool:=true},busSpramZeroValidBit p word ins T s h⟩ := by
    intro s hs
    have he := busSpramZeroDebusEn_value p word ins T s (R-1) h.enTy h.en
      hR h.enTree h.enWidth (h.enPresent ha) hq hs
    have hidx : R-1+1=R := by omega
    rw [hidx] at he
    simpa [src,R,busSpramZeroValidBit] using he
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (.delay p.bramLatency true) [src])[0]?.bind
    (·[t]?)).getD none = _
  exact busSpramZero_runDelay_value ins T t p.bramLatency true src
    {w:=1,bool:=true} (busSpramZeroValidBit p word ins T · h) hsrc ht

/-- The first misc wire carries the source's data-fanout delay. -/
theorem busSpramZeroDmisc0_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T,
      (ins[(if p.async then 5 else 4)-1]?.bind (·[s]?)).getD none=
        some ⟨ty,x s⟩) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroDmisc0 p word ins T) 1)[t]?.getD none =
      some ⟨ty,delayed p.fanLatency 0 x t⟩ := by
  let src := busSpramZeroInput ins T (if p.async then 5 else 4)
  have hsrc : ∀ s≤T, src[s]?.getD none=some ⟨ty,x s⟩ := by
    intro s hs
    simpa [src,busSpramZeroInput_sample ins T (if p.async then 5 else 4) s hs]
      using hx s hs
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (.delay p.fanLatency true) [src])[0]?.bind
    (·[t]?)).getD none = _
  exact busSpramZero_runDelay_value ins T t p.fanLatency true src ty x hsrc ht

/-- The second misc wire aligns with the read pipeline, retaining the
physical misc type at startup. -/
theorem busSpramZeroDmisc1_value (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T,
      (ins[(if p.async then 5 else 4)-1]?.bind (·[s]?)).getD none=
        some ⟨ty,x s⟩) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroDmisc1 p word ins T) 1)[t]?.getD none =
      some ⟨ty,delayed (p.fanLatency+p.bramLatency) 0 x t⟩ := by
  let src := busSpramZeroPort T (busSpramZeroDmisc0 p word ins T) 1
  have hsrc : ∀ s≤T, src[s]?.getD none=
      some ⟨ty,delayed p.fanLatency 0 x s⟩ := by
    intro s hs
    exact busSpramZeroDmisc0_value p word ins T s ty x hx hs
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (.delay p.bramLatency true) [src])[0]?.bind
    (·[t]?)).getD none = _
  rw [show delayed (p.fanLatency+p.bramLatency) 0 x =
    delayed p.bramLatency 0 (delayed p.fanLatency 0 x) by
      rw [delayed_delayed,Nat.add_comm]]
  exact busSpramZero_runDelay_value ins T t p.bramLatency true src ty
    (delayed p.fanLatency 0 x) hsrc ht

/-- Physical valid port of the successful generated netlist. -/
theorem busSinglePortRamZero_sem_valid_value (p : BusSinglePortRamZeroP)
    (word : ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ha : p.async=true) (ht : t≤T) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},
        delayed p.bramLatency 0 (busSpramZeroValidBit p word ins T · h) t⟩ := by
  rw [busSinglePortRamZero_sem p h.legal word h.selectedWord fuel T ins]
  have hv := busSpramZeroDen_value p word ins T t h ha ht
  cases hm : p.misc <;> simpa [busSpramZeroOutputs,ha,hm] using hv

/-- Physical misc port of the successful generated netlist. Its source port
is four in synchronous mode and five in asynchronous mode. -/
theorem busSinglePortRamZero_sem_misc_value (p : BusSinglePortRamZeroP)
    (word : ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (hm : p.misc=true)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T,
      (ins[(if p.async then 5 else 4)-1]?.bind (·[s]?)).getD none=
        some ⟨ty,x s⟩) (ht : t≤T) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[if p.async then 2 else 1]?.bind
      (·[t]?)).getD none =
      some ⟨ty,delayed (p.fanLatency+p.bramLatency) 0 x t⟩ := by
  rw [busSinglePortRamZero_sem p h.legal word h.selectedWord fuel T ins]
  have hv := busSpramZeroDmisc1_value p word ins T t ty x hx ht
  cases ha : p.async <;> simpa [busSpramZeroOutputs,ha,hm] using hv

theorem busSinglePortRamZero_sem_valid_startup (p : BusSinglePortRamZeroP)
    (word : ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ha : p.async=true)
    (ht : t≤T) (hstart : t<p.bramLatency) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},0⟩ := by
  simpa [delayed_of_lt 0 _ hstart] using
    busSinglePortRamZero_sem_valid_value p word ins T t fuel h ha ht

theorem busSinglePortRamZero_sem_misc_startup (p : BusSinglePortRamZeroP)
    (word : ℕ) (ins : Array BszStream) (T t fuel : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (hm : p.misc=true)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T,
      (ins[(if p.async then 5 else 4)-1]?.bind (·[s]?)).getD none=
        some ⟨ty,x s⟩) (ht : t≤T)
    (hstart : t<p.fanLatency+p.bramLatency) :
    ((Netlist.sem fuel (busSinglePortRamZero p) ins T)[if p.async then 2 else 1]?.bind
      (·[t]?)).getD none = some ⟨ty,0⟩ := by
  simpa [delayed_of_lt 0 _ hstart] using
    busSinglePortRamZero_sem_misc_value p word ins T t fuel h hm ty x hx ht

/-- Physical data port of the actual successfully generated netlist. -/
theorem busSinglePortRamZero_out_data_value (p : BusSinglePortRamZeroP)
    (word : ℕ) (nl : Netlist BSR) (hgen : busSinglePortRamZero p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (h : BusSpramZeroTypedPrefix p word (busSpramZeroOutInputs p inp t) t) :
    nl.out inp fuel 1 t =
      some ⟨{w:=((List.range (busSpramZeroCount p word)).map fun i =>
          (busSpramZeroBankWord p word (busSpramZeroOutInputs p inp t) t t h i).ty.w).sum},
        Casper.concat ((List.range (busSpramZeroCount p word)).map fun i =>
          ((busSpramZeroBankWord p word (busSpramZeroOutInputs p inp t) t t h i).bits,
            (busSpramZeroBankWord p word (busSpramZeroOutInputs p inp t) t t h i).ty.w))⟩ := by
  rw [busSinglePortRamZero_out p h.legal word h.selectedWord nl hgen inp fuel 1 t]
  simpa [busSpramZeroOutputs] using
    busSpramZeroBussify_value p word (busSpramZeroOutInputs p inp t) t t h (by omega)

theorem busSinglePortRamZero_out_data_bits (p : BusSinglePortRamZeroP)
    (word : ℕ) (nl : Netlist BSR) (hgen : busSinglePortRamZero p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (h : BusSpramZeroTypedPrefix p word (busSpramZeroOutInputs p inp t) t) :
    nl.out inp fuel 1 t =
      some ⟨{w:=busSpramZeroBits p},
        Casper.concat ((List.range (busSpramZeroCount p word)).map fun i =>
          ((busSpramZeroBankWord p word (busSpramZeroOutInputs p inp t) t t h i).bits,
            (busSpramZeroBankWord p word (busSpramZeroOutInputs p inp t) t t h i).ty.w))⟩ := by
  simpa [busSpramZeroBankWords_width p word (busSpramZeroOutInputs p inp t) t t h] using
    busSinglePortRamZero_out_data_value p word nl hgen inp fuel t h

theorem busSinglePortRamZero_out_data_startup (p : BusSinglePortRamZeroP)
    (word : ℕ) (nl : Netlist BSR) (hgen : busSinglePortRamZero p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (h : BusSpramZeroTypedPrefix p word (busSpramZeroOutInputs p inp t) t)
    (hstart : t<p.bramLatency) :
    nl.out inp fuel 1 t = some ⟨{w:=busSpramZeroBits p},0⟩ := by
  rw [busSinglePortRamZero_out p h.legal word h.selectedWord nl hgen inp fuel 1 t]
  have hv := busSinglePortRamZero_sem_data_startup p word
    (busSpramZeroOutInputs p inp t) t t fuel h (by omega) hstart
  rw [busSinglePortRamZero_sem p h.legal word h.selectedWord fuel t
    (busSpramZeroOutInputs p inp t)] at hv
  simpa [busSpramZeroOutputs] using hv

/-- Physical valid port, present exactly in asynchronous mode. -/
theorem busSinglePortRamZero_out_valid_value (p : BusSinglePortRamZeroP)
    (word : ℕ) (nl : Netlist BSR) (hgen : busSinglePortRamZero p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (h : BusSpramZeroTypedPrefix p word (busSpramZeroOutInputs p inp t) t)
    (ha : p.async=true) :
    nl.out inp fuel 2 t =
      some ⟨{w:=1,bool:=true},
        delayed p.bramLatency 0
          (busSpramZeroValidBit p word (busSpramZeroOutInputs p inp t) t · h) t⟩ := by
  rw [busSinglePortRamZero_out p h.legal word h.selectedWord nl hgen inp fuel 2 t]
  have hv := busSpramZeroDen_value p word (busSpramZeroOutInputs p inp t) t t h ha
    (by omega)
  cases hm : p.misc <;> simpa [busSpramZeroOutputs,ha,hm] using hv

/-- Physical misc port, including the source's conditional port numbering. -/
theorem busSinglePortRamZero_out_misc_value (p : BusSinglePortRamZeroP)
    (word : ℕ) (nl : Netlist BSR) (hgen : busSinglePortRamZero p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (h : BusSpramZeroTypedPrefix p word (busSpramZeroOutInputs p inp t) t)
    (hm : p.misc=true) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤t,
      ((busSpramZeroOutInputs p inp t)[(if p.async then 5 else 4)-1]?.bind
        (·[s]?)).getD none=some ⟨ty,x s⟩) :
    nl.out inp fuel (if p.async then 3 else 2) t =
      some ⟨ty,delayed (p.fanLatency+p.bramLatency) 0 x t⟩ := by
  rw [busSinglePortRamZero_out p h.legal word h.selectedWord nl hgen inp fuel
    (if p.async then 3 else 2) t]
  have hv := busSpramZeroDmisc1_value p word (busSpramZeroOutInputs p inp t) t t ty x hx
    (by omega)
  cases ha : p.async <;> simpa [busSpramZeroOutputs,ha,hm] using hv

theorem busSinglePortRamZero_out_valid_startup (p : BusSinglePortRamZeroP)
    (word : ℕ) (nl : Netlist BSR) (hgen : busSinglePortRamZero p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (h : BusSpramZeroTypedPrefix p word (busSpramZeroOutInputs p inp t) t)
    (ha : p.async=true) (hstart : t<p.bramLatency) :
    nl.out inp fuel 2 t = some ⟨{w:=1,bool:=true},0⟩ := by
  simpa [delayed_of_lt 0 _ hstart] using
    busSinglePortRamZero_out_valid_value p word nl hgen inp fuel t h ha

theorem busSinglePortRamZero_out_misc_startup (p : BusSinglePortRamZeroP)
    (word : ℕ) (nl : Netlist BSR) (hgen : busSinglePortRamZero p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (h : BusSpramZeroTypedPrefix p word (busSpramZeroOutInputs p inp t) t)
    (hm : p.misc=true) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤t,
      ((busSpramZeroOutInputs p inp t)[(if p.async then 5 else 4)-1]?.bind
        (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hstart : t<p.fanLatency+p.bramLatency) :
    nl.out inp fuel (if p.async then 3 else 2) t = some ⟨ty,0⟩ := by
  simpa [delayed_of_lt 0 _ hstart] using
    busSinglePortRamZero_out_misc_value p word nl hgen inp fuel t h hm ty x hx

end Casper.Blocks
