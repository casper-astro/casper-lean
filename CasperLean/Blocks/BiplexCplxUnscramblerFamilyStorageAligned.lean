import CasperLean.Blocks.BiplexCplxUnscramblerFamilyStorage

namespace Casper.BiplexCplxUnscrambler.Storage
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.FFT

/-- In both order cases, the child port observed at the common clock
belongs to the requested frame. No assumption about the memory at reset. -/
theorem child_data_service_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram second : Bool) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (marker T frame : Nat) (j : Fin (2^p.FFTSize))
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u)
    (S : Service p en marker T)
    (ht : reorderMarker p bram marker+1+frame*2^p.FFTSize+j.val≤T) :
    childData p hn bram second ty rst en x y
      (reorderMarker p bram marker+1+frame*2^p.FFTSize+j.val)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p marker frame x y)
        (biplexReorderIndex (p.FFTSize-1) second j.val) second := by
  by_cases ho : second=false ∧ p.FFTSize≤2
  · obtain ⟨rfl,hsz⟩ := ho
    have hi : biplexReorderIndex (p.FFTSize-1) false j.val = j.val := by
      have hj := j.isLt
      generalize j.val = i at hj ⊢
      rcases (show p.FFTSize=1 ∨ p.FFTSize=2 by omega) with h|h
      · rw [h] at hj ⊢
        have hu : i < 2 := by simpa using hj
        interval_cases i <;> decide
      · rw [h] at hj ⊢
        exact biplexReorderIndex_two_identity _ hj
    rw [hi]
    exact small_left_service_frame p hn hsz bram ty rst en x y marker T frame j hr S ht
  · have htime : reorderMarker p bram marker+1+frame*2^p.FFTSize+j.val =
        (marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+validDelay p bram second := by
      simp only [reorderMarker,common_delay,Nat.add_mul,Nat.one_mul]
      omega
    rw [htime] at ht ⊢
    exact order_two_service_frame p hn bram second ho ty rst en x y marker T frame j hr S ht

theorem child_sync_service (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (rst en : Nat → Bool) (marker T t : Nat)
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u)
    (S : Service p en marker T) (hm : reorderMarker p bram marker≤t) (ht : t≤T) :
    childSync p hn bram false rst en t=syncImpulse (reorderMarker p bram marker) t := by
  by_cases h : p.FFTSize≤2
  · exact small_child_sync_service p hn h bram rst en marker T t hr S hm ht
  let c := cfg p hn bram false {w:=1,bool:=true}
    (childReset rst) (childEnable p en) (fun _ => 0)
  have hs : ∀ u, marker+1≤u → u≤T → c.sync u=decide (u=marker+1) := by
    intro u hu hut
    simpa [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.sync,syncImpulse] using
      child_reset_service rst marker T u hr hu hut
  have he : ∀ u, marker+1≤u → u≤T → c.en u=true := by
    intro u hu hut
    exact child_enable_service p en marker T u S hu hut
  have hlat : (marker+1)+2^p.FFTSize+c.o2P+(c.bl+c.fl)=reorderMarker p bram marker := by
    simp [reorderMarker,validDelay,h,c,cfg,bcuReorderCfg,Reorder.HW.Cfg.o2P]
    omega
  have h := reorderSyncOut_history c (marker+1) c.o2P (c.bl+c.fl) T t hs he
    (by rw [hlat]; exact hm) ht
  rw [hlat] at h
  simpa [childSync,show ¬p.FFTSize≤2 by omega,Reorder.HW.Cfg.o2SyncOut,c,syncImpulse] using h

theorem serviced_frame_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ins : Array BcuStream) (T marker frame : Nat)
    (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y)
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u) (S : Service p en marker T)
    (j : Fin (2^p.FFTSize)) (q : Bool)
    (ht : outputFrameStart p bram marker+frame*2^p.FFTSize+j.val≤T) :
    ((run p bram ins T)[if q then 1 else 0]?.bind
      (·[outputFrameStart p bram marker+frame*2^p.FFTSize+j.val]?)).getD none=
      some ⟨ty,biplexUnscramblePure (p.FFTSize-1) (bcuInputFrame p marker frame x y) j.val q⟩ := by
  let r := qualifiedSync p hn bram rst en
  let e := childValid p bram false en
  let a := childData p hn bram false ty rst en x y
  let b := childData p hn bram true ty rst en x y
  let M := reorderMarker p bram marker
  let t := outputFrameStart p bram marker+frame*2^p.FFTSize+j.val
  have hs : ∀ u, M≤u → u≤T → r u=syncImpulse M u := by
    intro u hu hut
    have valid := child_valid_service p bram en marker T u S (by
      dsimp [M,reorderMarker] at hu
      omega) hut
    simp [r,qualifiedSync,valid,child_sync_service p hn bram rst en marker T u hr S hu hut,M]
  have he : p.async=true → ∀ u, M<u → u≤T → e u=true := by
    intro _ u hu hut
    apply child_valid_service p bram en marker T u S _ hut
    dsimp [M,reorderMarker] at hu
    omega
  have hmod : (frame*2^p.FFTSize+j.val)%2^p.FFTSize=j.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  have hprev : t-1=M+1+frame*2^p.FFTSize+j.val := by
    simp only [t,M,outputFrameStart]
    omega
  have hsel := selector_after_service p hn r e M T (frame*2^p.FFTSize+j.val)
    hs he (by simp only [outputFrameStart] at ht; omega)
  have ha := child_data_service_frame p hn bram false ty rst en x y marker T frame j hr S
    (by simp only [outputFrameStart] at ht; omega)
  have hb := child_data_service_frame p hn bram true ty rst en x y marker T frame j hr S
    (by simp only [outputFrameStart] at ht; omega)
  rw [data_contract p hn bram ins T ty rst en x y H q _ ht]
  change (some ⟨ty,bcuBarrelBits p r e a b q t⟩ : Option TV)=_
  simp only [bcuBarrelBits,delayed,show 1≤t by dsimp [t,outputFrameStart]; omega,
    ↓reduceIte,hprev,show M+1+frame*2^p.FFTSize+j.val=M+1+(frame*2^p.FFTSize+j.val) by omega,
    hsel,hmod]
  dsimp only [a,b]
  rw [show M+1+(frame*2^p.FFTSize+j.val)=
    reorderMarker p bram marker+1+frame*2^p.FFTSize+j.val by dsimp [M]; omega]
  rw [ha,hb]
  have hj : j.val<2^((p.FFTSize-1)+1) := by
    simpa only [show p.FFTSize-1+1=p.FFTSize by omega] using j.isLt
  have hhalf : j.val/2^(p.FFTSize-1)<2 :=
    Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hj)
  simp only [biplexUnscramblePure,Nat.mod_eq_of_lt hhalf]

/-- Exact event identity for both async modes under source-side service. -/
theorem serviced_event_delivery (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (s : Nat) (hsize : p.FFTSize=s+1) (ins : Array BcuStream)
    (T marker frame : Nat) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y)
    (hr : ∀ t, marker≤t → t≤T → rst t=syncImpulse marker t)
    (S : Service p en marker T) (e : Event s)
    (ht : outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e≤T) :
    ((run p bram ins T)[if e.lane then 1 else 0]?.bind
      (·[outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e]?)).getD none=
      some ⟨ty,sourceEventValue p marker frame x y (routeEvent e)⟩ := by
  let j : Fin (2^p.FFTSize) := ⟨eventTime e,by simpa [hsize] using eventTime_lt e⟩
  rw [serviced_frame_contract p hn bram ins T marker frame ty rst en x y H hr S j e.lane ht]
  rw [biplexUnscramblePure_index (p.FFTSize-1) _ j.val
    (by simp [show p.FFTSize-1+1=p.FFTSize by omega])]
  have hs : p.FFTSize-1=s := by omega
  cases hl : e.lane <;> cases hh : e.half <;>
    simp [j,bcuInputFrame,sourceEventValue,routeEvent,eventTime,hs,hl,hh,
      Nat.mod_eq_of_lt e.low.isLt]

/-- Synchronous specialization of the storage-complete event theorem. -/
theorem event_delivery (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (_ha : p.async=false) (he : p.syncEnableDefault=true) (s : Nat)
    (hsize : p.FFTSize=s+1) (ins : Array BcuStream) (T marker frame : Nat)
    (ty : Ty) (rst : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst (fun _ => true) x y)
    (hr : ∀ t, marker≤t → t≤T → rst t=syncImpulse marker t)
    (e : Event s)
    (ht : outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e≤T) :
    ((run p bram ins T)[if e.lane then 1 else 0]?.bind
      (fun a => a[outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e]?)).getD none=
      some ⟨ty,sourceEventValue p marker frame x y (routeEvent e)⟩ := by
  exact serviced_event_delivery p hn bram s hsize ins T marker frame ty rst (fun _ => true)
    x y H hr ⟨fun _ => he,fun _ _ _ _ => rfl⟩ e ht

/-- The event map is bijective independently of payload values, and every
event within a complete synchronous frame is delivered by the actual runner. -/
theorem frame_delivery_bijection (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (s : Nat) (hsize : p.FFTSize=s+1) (ins : Array BcuStream) (T marker frame : Nat)
    (ty : Ty) (rst : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst (fun _ => true) x y)
    (hr : ∀ t, marker≤t → t≤T → rst t=syncImpulse marker t) :
    Function.Bijective (@routeEvent s) ∧
    ∀ e : Event s, outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e≤T →
      ((run p bram ins T)[if e.lane then 1 else 0]?.bind
        (fun a => a[outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e]?)).getD none=
        some ⟨ty,sourceEventValue p marker frame x y (routeEvent e)⟩ := by
  exact ⟨routeEvent_bijective s,fun e ht =>
    event_delivery p hn bram ha he s hsize ins T marker frame ty rst x y H hr e ht⟩

/-- Bijection on Nat x Event preserves the frame as well as the lane and
sample identity. Every serviced event is delivered for each resolved storage
choice, with arbitrary equal or unequal payloads. -/
theorem serviced_frame_delivery_bijection (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (bram : Bool) (s : Nat) (hsize : p.FFTSize=s+1)
    (ins : Array BcuStream) (T marker : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y)
    (hr : ∀ t, marker≤t → t≤T → rst t=syncImpulse marker t)
    (S : Service p en marker T) :
    Function.Bijective (@routeFrameEvent s) ∧
    ∀ (frame : Nat) (e : Event s),
      outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e≤T →
      ((run p bram ins T)[if e.lane then 1 else 0]?.bind
        (fun a => a[outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e]?)).getD none=
        some ⟨ty,sourceEventValue p marker frame x y (routeEvent e)⟩ := by
  exact ⟨routeFrameEvent_bijective s,fun frame e ht =>
    serviced_event_delivery p hn bram s hsize ins T marker frame ty rst en x y H hr S e ht⟩

/-- Explicit legal payload-producing prefixes for both interface modes and
every resolved storage choice in the aligned branch. -/
theorem serviced_payload_witness (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (hc : p.async=false → p.syncEnableDefault=true)
    (s : Nat) (hsize : p.FFTSize=s+1) (ty : Ty) (x y : Nat → Nat)
    (marker frame : Nat) (e : Event s) :
    let T := outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e
    let ins := inputWitness T ty (syncImpulse marker) (fun _ => true) x y
    ((run p bram ins T)[if e.lane then 1 else 0]?.bind (fun a => a[T]?)).getD none=
      some ⟨ty,sourceEventValue p marker frame x y (routeEvent e)⟩ := by
  dsimp only
  exact serviced_event_delivery p hn bram s hsize _ _ marker frame ty (syncImpulse marker)
    (fun _ => true) x y (input_witness_legal p _ ty _ _ x y) (fun _ _ _ => rfl)
    ⟨hc,fun _ _ _ _ => rfl⟩ e (Nat.le_refl _)

/-- Synchronous payload witness for arbitrary source payload streams and each
resolved storage branch. -/
theorem payload_witness (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (ha : p.async=false) (he : p.syncEnableDefault=true)
    (s : Nat) (hsize : p.FFTSize=s+1) (ty : Ty) (x y : Nat → Nat)
    (marker frame : Nat) (e : Event s) :
    let T := outputFrameStart p bram marker+frame*2^p.FFTSize+eventTime e
    let ins := inputWitness T ty (syncImpulse marker) (fun _ => true) x y
    ((run p bram ins T)[if e.lane then 1 else 0]?.bind (fun a => a[T]?)).getD none=
      some ⟨ty,sourceEventValue p marker frame x y (routeEvent e)⟩ := by
  dsimp only
  exact event_delivery p hn bram ha he s hsize _ _ marker frame ty (syncImpulse marker) x y
    (input_witness_legal p _ ty _ _ x y) (fun _ _ _ => rfl) e (Nat.le_refl _)

/-- For F=1 the BRAM branch has pre-delay four and two barrel clocks. -/
theorem size_one_bram_valid_clock (p : BiplexCplxUnscramblerP) (h : p.FFTSize=1)
    (ha : p.async=true) (en : Nat → Bool) (s : Nat) :
    outputValid p true en (s+p.bramLatency+6)=en s := by
  have he := valid_event_identity p ha true en s
  simpa [common_delay,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he


/-- First bin on pol2 for F=1. -/
theorem size_one_first_payload (p : BiplexCplxUnscramblerP) (hsz : p.FFTSize=1)
    (bram : Bool) (hc : p.async=false → p.syncEnableDefault=true)
    (ty : Ty) (x y : Nat → Nat) (marker : Nat) :
    let T := outputFrameStart p bram marker
    let ins := inputWitness T ty (syncImpulse marker) (fun _ => true) x y
    ((run p bram ins T)[1]?.bind (·[T]?)).getD none=some ⟨ty,x (marker+2)⟩ := by
  let j : Fin (2^p.FFTSize) := ⟨0,pow_pos (by decide) _⟩
  have h := serviced_frame_contract p (by omega) bram
    (inputWitness (outputFrameStart p bram marker) ty (syncImpulse marker) (fun _ => true) x y)
    (outputFrameStart p bram marker) marker 0 ty (syncImpulse marker) (fun _ => true) x y
    (input_witness_legal p _ ty _ _ x y) (fun _ _ _ => rfl) ⟨hc,fun _ _ _ _ => rfl⟩
    j true (by simp [j])
  rw [biplexUnscramblePure_index _ _ _ (by simp [j])] at h
  simpa [j,hsz,bcuInputFrame,reverseBits,Nat.add_assoc] using h

end Casper.BiplexCplxUnscrambler.Storage
