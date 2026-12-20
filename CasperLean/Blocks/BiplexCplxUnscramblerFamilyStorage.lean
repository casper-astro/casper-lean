import CasperLean.Blocks.BiplexCplxUnscramblerFamilyContract

namespace Casper.BiplexCplxUnscrambler.Storage
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.FFT

/-- Resolved source branch; its Boolean is the result of the actual threshold
comparison, after host evaluation.  No raw evaluator is assumed here. -/
def latency (p : BiplexCplxUnscramblerP) (bram : Bool) : Nat :=
  if bram then if p.FFTSize-1>11 then 3 else 2 else 0

/-- The two compute_order calls specialize to this asymmetric increment.
The proof below relates it to the permutation calculation for both maps. -/
def mapDelay (p : BiplexCplxUnscramblerP) (bram second : Bool) : Nat :=
  latency p bram + if second = true ∧ p.FFTSize ≤ 2 then 1 else 0

theorem source_delays (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize) (bram : Bool) :
    let two := fun b => computeOrder ((bcuMap p b).map Int.toNat) = some 2
    mapDelay p bram false = latency p bram + (if two false ∧ ¬two true then 1 else 0) ∧
    mapDelay p bram true = latency p bram + (if two true ∧ ¬two false then 1 else 0) := by
  by_cases h : p.FFTSize ≤ 2 <;> simp [bcuMap_computeOrder p false hn,
    bcuMap_computeOrder p true hn,mapDelay,h]

def params (p : BiplexCplxUnscramblerP) (bram second : Bool) : ReorderP :=
  reorderSyncParams (bcuMap p second) (mapDelay p bram second) p.bramLatency 0 bram

def primitive (p : BiplexCplxUnscramblerP) (bram second : Bool) : Prim :=
  .lib "casper_library_reorder/reorder"
    [("map",mat2str (bcuMap p second)),("bram_latency",toString p.bramLatency),
      ("map_latency",toString (mapDelay p bram second)),("bram_map",Prim.onOff bram)]
    3 3 (Netlist.sem 64 (reorder (params p bram second)))

def drawing (p : BiplexCplxUnscramblerP) (bram second : Bool) : Netlist ReorderV :=
  if second=false ∧ p.FFTSize≤2 then
    reorderSyncO1Raw (bcuMap p second) (mapDelay p bram second) p.bramLatency 0
  else reorderSyncO2Raw (bcuMap p second) (mapDelay p bram second) p.bramLatency 0 bram

theorem generate (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool) :
    reorder (params p bram second)=.ok (drawing p bram second) := by
  have hN : 2≤(bcuMap p second).length := by
    rw [bcuMap_length p second hn]
    exact le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hp : 2^(Nat.log2 ((bcuMap p second).length-1)+1)=(bcuMap p second).length := by
    rw [bcuMap_address_width p second hn,bcuMap_length p second hn]
  have ho := bcuMap_computeOrder p second hn
  unfold params drawing
  split_ifs with h
  · exact reorderSyncO1_generate _ _ _ _ _ hN hp (by simpa only [ite_eq_left h] using ho)
  · exact reorderSyncO2_generate _ _ _ _ _ hN hp (by simpa only [ite_eq_right h] using ho)

/-- The actual source first stage and its actual generated reorder children. -/
def runReorder (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) (second : Bool) : BcuOutputs :=
  let b := bcurBarrel0 p ins T
  let en := if p.async then bcurAt b T 3 else bcurAt (bcurEnableConst p ins T) T 0
  runBlockStreams ins T (primitive p bram second)
    [bcurAt b T 0,en,bcurAt b T (if second then 2 else 1)]

/-- Logical l0 qualifies the left reorder's marker before both consumers.
Missing samples propagate through the gate. -/
def runMarker (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) : BcuStream :=
  let r := runReorder p bram ins T false
  if p.async then Array.ofFn fun t : Fin (T+1) => do
    let s ← (bcurAt r T 0)[t.val]?.getD none
    let v ← (bcurAt r T 1)[t.val]?.getD none
    return syncTV (s.bits != 0 && v.bits != 0)
  else bcurAt r T 0

def runCounter (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) : BcuOutputs :=
  let r := runReorder p bram ins T false
  runBlockStreams ins T (bcuCounter p)
    ([runMarker p bram ins T] ++ if p.async then [bcurAt r T 1] else [])

def runBarrel (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) : BcuOutputs :=
  let a := runReorder p bram ins T false
  let b := runReorder p bram ins T true
  runBlockStreams ins T (bcuBarrelPrim p)
    ([bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T)
        (runCounter p bram ins T))) T 0,
      runMarker p bram ins T,bcurAt a T 2,bcurAt b T 2] ++
      if p.async then [bcurAt b T 1] else [])

/-- Concrete optional-stream execution of the source-wired primitive/child
composition.  Data, selector, sync, and right-child valid are separate wires. -/
def run (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) : BcuOutputs :=
  let b := runBarrel p bram ins T
  #[bcurAt (bcurPort ins T 1 b 1) T 0,bcurAt (bcurPort ins T 2 b 2) T 0,
    bcurAt (bcurPort ins T 3 b 0) T 0] ++
  if p.async then #[bcurAt (bcurPort ins T 4 b 3) T 0] else #[]

theorem size_one_bram_latency (p : BiplexCplxUnscramblerP) (h : p.FFTSize=1) :
    latency p true=2 := by simp [latency,h]

/-- Independent HW state: the selected map latency changes, while BRAM latency
and its actual type-dependent power-up words retain their source values. -/
def cfg (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (ty : Ty) (rst en : Nat → Bool) (data : Nat → Nat) : Reorder.HW.Cfg (2^p.FFTSize) 1 Nat :=
  {bcuReorderCfg p hn second ty rst en data with ml := mapDelay p bram second}

def validDelay (p : BiplexCplxUnscramblerP) (bram second : Bool) : Nat :=
  mapDelay p bram second+(if second=false ∧ p.FFTSize≤2 then 2 else 1)+p.bramLatency

def childValid (p : BiplexCplxUnscramblerP) (bram second : Bool) (en : Nat → Bool) : Nat → Bool :=
  delayed (validDelay p bram second) false (BiplexCplxUnscrambler.childEnable p en)

def childData (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat) (t : Nat) : Nat :=
  let c := cfg p hn bram second ty (childReset rst) (childEnable p en)
    (bcuBarrelBits p rst en x y second)
  if second=false ∧ p.FFTSize≤2 then c.o1Dout 0 t else c.o2Dout 0 t

def childSync (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (rst en : Nat → Bool) (t : Nat) : Bool :=
  let c := cfg p hn bram second {w:=1,bool:=true} (childReset rst) (childEnable p en) (fun _ => 0)
  if second=false ∧ p.FFTSize≤2 then c.o1SyncOut t else c.o2SyncOut t

def qualifiedSync (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (rst en : Nat → Bool) (t : Nat) : Bool :=
  childSync p hn bram false rst en t && (!p.async || childValid p bram false en t)

def outputData (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat) (q : Bool) : Nat → Nat :=
  bcuBarrelBits p (qualifiedSync p hn bram rst en) (childValid p bram false en)
    (childData p hn bram false ty rst en x y) (childData p hn bram true ty rst en x y) q

def outputSync (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (rst en : Nat → Bool) : Nat → Bool := delayed 1 false (qualifiedSync p hn bram rst en)

def outputValid (p : BiplexCplxUnscramblerP) (bram : Bool) (en : Nat → Bool) : Nat → Bool :=
  delayed 1 false (childValid p bram true en)

theorem child_sem_data (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (fuel : Nat) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (data : Nat → Nat)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (syncTV (en s)))
    (hd : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,data s⟩)
    (t : Nat) (ht : t≤T) :
    let c := cfg p hn bram second ty rst en data
    ((Netlist.sem fuel (reorder (params p bram second)) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨ty,if second=false ∧ p.FFTSize≤2 then c.o1Dout 0 t else c.o2Dout 0 t⟩ := by
  let c := cfg p hn bram second ty rst en data
  have hl := bcuMap_length p second hn
  have hN : 2≤(bcuMap p second).length := by
    rw [hl]
    exact le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hp : 2^(Nat.log2 ((bcuMap p second).length-1)+1)=(bcuMap p second).length := by
    rw [bcuMap_address_width p second hn,hl]
  dsimp only
  by_cases ho : second=false ∧ p.FFTSize≤2
  · rw [ite_eq_left ho]
    have horder : computeOrder ((bcuMap p second).map Int.toNat)=some 1 := by
      rw [bcuMap_computeOrder p second hn,ite_eq_left ho]
    exact reorderSyncO1_data_hw c (bcuMap p second) hl hN hp horder rfl rfl bram fuel ins T t ty
      (by simpa [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.en,reorderBit,syncTV] using he)
      (by simpa [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.din] using hd) ht
  · rw [ite_eq_right ho]
    have horder : computeOrder ((bcuMap p second).map Int.toNat)=some 2 := by
      rw [bcuMap_computeOrder p second hn,ite_eq_right ho]
    have hm : RdoMapMatches c (bcuMap p second) := by
      intro i
      exact bcuPermutation_source p hn second i
    exact reorderSyncO2_data_hw c (bcuMap p second) hl hN hp horder rfl hm rfl rfl rfl
      (mapDelay p bram second) p.bramLatency 0 rfl rfl rfl bram fuel ins T t ty
      (fun _ => rfl) hs he hd ht

theorem child_sem_sync (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (fuel : Nat) (ins : Array BcuStream) (T : Nat) (rst en : Nat → Bool)
    (hs : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (syncTV (en s)))
    (t : Nat) (ht : t≤T) :
    let c := cfg p hn bram second {w:=1,bool:=true} rst en (fun _ => 0)
    ((Netlist.sem fuel (reorder (params p bram second)) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (if second=false ∧ p.FFTSize≤2 then c.o1SyncOut t else c.o2SyncOut t)) := by
  let c := cfg p hn bram second {w:=1,bool:=true} rst en (fun _ => 0)
  have hl := bcuMap_length p second hn
  have hN : 2≤(bcuMap p second).length := by
    rw [hl]
    exact le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hp : 2^(Nat.log2 ((bcuMap p second).length-1)+1)=(bcuMap p second).length := by
    rw [bcuMap_address_width p second hn,hl]
  dsimp only
  by_cases ho : second=false ∧ p.FFTSize≤2
  · rw [ite_eq_left ho]
    have horder : computeOrder ((bcuMap p second).map Int.toNat)=some 1 := by
      rw [bcuMap_computeOrder p second hn,ite_eq_left ho]
    exact reorderSyncO1_sync_hw c (bcuMap p second) hl bram hN hp horder rfl fuel ins T t hs he ht
  · rw [ite_eq_right ho]
    have horder : computeOrder ((bcuMap p second).map Int.toNat)=some 2 := by
      rw [bcuMap_computeOrder p second hn,ite_eq_right ho]
    exact reorderSyncO2_sync_hw c (bcuMap p second) hl bram hN hp horder rfl fuel ins T t hs he ht

theorem child_sem_valid (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (fuel : Nat) (ins : Array BcuStream) (T : Nat) (en : Nat → Bool)
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (syncTV (en s)))
    (t : Nat) (ht : t≤T) :
    ((Netlist.sem fuel (reorder (params p bram second)) ins T)[1]?.bind (·[t]?)).getD none=
      some (syncTV (delayed (validDelay p bram second) false en t)) := by
  rw [generate p hn bram second]
  unfold drawing validDelay
  split_ifs with ho
  · simp only [Netlist.sem]
    rw [reorderO1_run]
    have h := reorderO1_valid_value (bcuMap p second) (mapDelay p bram second) p.bramLatency 0
      ins T {w:=1,bool:=true} (fun s => if en s then 1 else 0) (by simpa [syncTV] using he) t ht
    simpa [reorderRunAt,reorderO1Outputs,syncTV,word_delay] using h
  · simp only [Netlist.sem]
    rw [reorderO2_run]
    have h := reorderO2_valid_value (bcuMap p second) (mapDelay p bram second) p.bramLatency 0 bram
      ins T {w:=1,bool:=true} (fun s => if en s then 1 else 0) (by simpa [syncTV] using he) t ht
    simpa [reorderRunAt,reorderO2Outputs,syncTV,word_delay] using h

theorem child_data_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram second : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (bcurAt (runReorder p bram ins T second) T 2)[t]?.getD none=
      some ⟨ty,childData p hn bram second ty rst en x y t⟩ := by
  have hs (s : Nat) (hst : s≤T) := first_sync p ins T ty rst en x y H s hst
  have he (s : Nat) (hst : s≤T) := first_enable p ins T ty rst en x y H s hst
  have hd (s : Nat) (hst : s≤T) :=
    bcurBarrel0_data p hn ins T {w:=1,bool:=true} {w:=1,bool:=true} ty rst en x y
      (by simpa [syncTV] using H.sync) (by simpa [syncTV] using H.enable)
      H.left H.right second s hst
  rw [bcurAt_sample]
  unfold runReorder primitive
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  let ci : Array BcuStream := #[bcurAt (bcurBarrel0 p ins T) T 0,
    if p.async then bcurAt (bcurBarrel0 p ins T) T 3
      else bcurAt (bcurEnableConst p ins T) T 0,
    bcurAt (bcurBarrel0 p ins T) T (if second then 2 else 1)]
  have h := child_sem_data p hn bram second 64 ci T ty (childReset rst) (childEnable p en)
    (bcuBarrelBits p rst en x y second) (by simpa [ci] using hs)
    (by simpa [ci] using he) (by simpa [ci] using hd) t ht
  simpa only [ci,childData] using h

theorem child_sync_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram second : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (bcurAt (runReorder p bram ins T second) T 0)[t]?.getD none=
      some (syncTV (childSync p hn bram second rst en t)) := by
  have hs (s : Nat) (hst : s≤T) := first_sync p ins T ty rst en x y H s hst
  have he (s : Nat) (hst : s≤T) := first_enable p ins T ty rst en x y H s hst
  rw [bcurAt_sample]
  unfold runReorder primitive
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  let ci : Array BcuStream := #[bcurAt (bcurBarrel0 p ins T) T 0,
    if p.async then bcurAt (bcurBarrel0 p ins T) T 3
      else bcurAt (bcurEnableConst p ins T) T 0,
    bcurAt (bcurBarrel0 p ins T) T (if second then 2 else 1)]
  have h := child_sem_sync p hn bram second 64 ci T (childReset rst) (childEnable p en)
    (by simpa [ci] using hs) (by simpa [ci] using he) t ht
  simpa only [ci,childSync] using h

theorem child_valid_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram second : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (bcurAt (runReorder p bram ins T second) T 1)[t]?.getD none=
      some (syncTV (childValid p bram second en t)) := by
  have he (s : Nat) (hst : s≤T) := first_enable p ins T ty rst en x y H s hst
  rw [bcurAt_sample]
  unfold runReorder primitive
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  let ci : Array BcuStream := #[bcurAt (bcurBarrel0 p ins T) T 0,
    if p.async then bcurAt (bcurBarrel0 p ins T) T 3
      else bcurAt (bcurEnableConst p ins T) T 0,
    bcurAt (bcurBarrel0 p ins T) T (if second then 2 else 1)]
  have h := child_sem_valid p hn bram second 64 ci T (childEnable p en)
    (by simpa [ci] using he) t ht
  simpa only [ci,childValid] using h

theorem marker_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (runMarker p bram ins T)[t]?.getD none =
      some (syncTV (qualifiedSync p hn bram rst en t)) := by
  have hs := child_sync_contract p hn bram false ins T ty rst en x y H t ht
  have hv := child_valid_contract p hn bram false ins T ty rst en x y H t ht
  cases ha : p.async
  · simpa only [runMarker, ha, Bool.false_eq_true, ↓reduceIte, qualifiedSync,
      Bool.not_false, Bool.true_or, Bool.and_true] using hs
  · simp only [runMarker, ha, ↓reduceIte, Array.getElem?_ofFn, show t < T + 1 by omega,
      hs, hv, qualifiedSync]
    cases childSync p hn bram false rst en t <;> cases childValid p bram false en t <;> rfl

theorem counter_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (bcurAt (runCounter p bram ins T) T 0)[t]?.getD none=
      some ⟨{w:=p.FFTSize},bcuPhase p (qualifiedSync p hn bram rst en)
        (childValid p bram false en) t⟩ := by
  rw [bcurAt_sample]
  exact bcuCounter_run_value p ins T _ _ {w:=1,bool:=true} {w:=1,bool:=true}
    (qualifiedSync p hn bram rst en) (childValid p bram false en)
    (fun s hs => by simpa [syncTV] using marker_contract p hn bram ins T ty rst en x y H s hs)
    (fun _ s hs => by simpa [syncTV] using child_valid_contract p hn bram false ins T ty rst en x y H s hs)
    t ht

theorem selector_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T)
      (runCounter p bram ins T))) T 0)[t]?.getD none=
      some ⟨{w:=1},bcuSelect p (qualifiedSync p hn bram rst en)
        (childValid p bram false en) t⟩ := by
  have h := bcurConv_value ins T _
    (fun s => decide (2^(p.FFTSize-1)≤bcuPhase p (qualifiedSync p hn bram rst en)
      (childValid p bram false en) s))
    (fun s hs => bcurRel_value ins T _ _ _ _ _
      (fun u hu => bcurConstant_value p hn ins T u hu)
      (fun u hu => counter_contract p hn bram ins T ty rst en x y H u hu) s hs) t ht
  simpa [bcuSelect] using h

theorem data_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (q : Bool) (t : Nat) (ht : t≤T) :
    ((run p bram ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none=
      some ⟨ty,outputData p hn bram ty rst en x y q t⟩ := by
  have h := bcuBarrel_run_data p ins T _ (runMarker p bram ins T)
    _ _ (bcurAt (runReorder p bram ins T true) T 1) ty
    (fun s => ⟨{w:=1},bcuSelect p (qualifiedSync p hn bram rst en)
      (childValid p bram false en) s⟩)
    (childData p hn bram false ty rst en x y) (childData p hn bram true ty rst en x y)
    (by simp) (fun s hs => selector_contract p hn bram ins T ty rst en x y H s hs)
    (fun s hs => child_data_contract p hn bram false ins T ty rst en x y H s hs)
    (fun s hs => child_data_contract p hn bram true ins T ty rst en x y H s hs) q t ht
  have hb : (bcurAt (runBarrel p bram ins T) T (if q then 2 else 1))[t]?.getD none=
      some ⟨ty,outputData p hn bram ty rst en x y q t⟩ := by
    simpa only [runBarrel,biplexBarrelDataBits,bcuBarrelBits,outputData,bcuSelect_selection] using h
  cases ha : p.async <;> cases q <;>
    simpa [run,bcurPort,runBlockStreams,bcurAt,ha] using hb

theorem sync_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    ((run p bram ins T)[2]?.bind (·[t]?)).getD none=
      some (syncTV (outputSync p hn bram rst en t)) := by
  have h : (bcurAt (runBarrel p bram ins T) T 0)[t]?.getD none=
      some ⟨{w:=1,bool:=true},delayed 1 0
        (fun s => if qualifiedSync p hn bram rst en s then 1 else 0) t⟩ :=
    bcuBarrel_run_sync p ins T _ _ _ _ _ {w:=1,bool:=true} _
      (fun s hs => by simpa [syncTV] using marker_contract p hn bram ins T ty rst en x y H s hs) t ht
  rw [word_delay] at h
  have hb : (bcurAt (runBarrel p bram ins T) T 0)[t]?.getD none=
      some (syncTV (outputSync p hn bram rst en t)) := h
  cases ha : p.async <;>
    simpa [run,bcurPort,runBlockStreams,bcurAt,ha] using hb

theorem valid_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async=true) (bram : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    ((run p bram ins T)[3]?.bind (·[t]?)).getD none=
      some (syncTV (outputValid p bram en t)) := by
  have h : (bcurAt (runBarrel p bram ins T) T 3)[t]?.getD none=
      some ⟨{w:=1,bool:=true},delayed 1 0
        (fun s => if childValid p bram true en s then 1 else 0) t⟩ :=
    bcuBarrel_run_valid p ha ins T _ _ _ _ _ {w:=1,bool:=true} _
      (fun s hs => by simpa [syncTV] using child_valid_contract p hn bram true ins T ty rst en x y H s hs) t ht
  rw [word_delay] at h
  have hb : (bcurAt (runBarrel p bram ins T) T 3)[t]?.getD none=
      some (syncTV (outputValid p bram en t)) := h
  simpa [run,bcurPort,runBlockStreams,bcurAt,ha] using hb

theorem output_size (p : BiplexCplxUnscramblerP) (bram : Bool) (ins : Array BcuStream) (T : Nat) :
    (run p bram ins T).size=(if p.async then 4 else 3) := by
  cases h : p.async <;> simp [run,h]

/-- Every public stream covers exactly the bounded physical clocks 0 through T,
even for optional or ill-typed input arrays. The final generated barrel's real
register/mux streams supply this length independently of their sample values. -/
theorem output_stream_size (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T q : Nat) (hq : q<(if p.async then 4 else 3)) :
    ((run p bram ins T)[q]?.getD #[]).size=T+1 := by
  cases ha : p.async
  · have hq' : q=0 ∨ q=1 ∨ q=2 := by simp [ha] at hq; omega
    rcases hq' with rfl | rfl | rfl <;>
      simp [run,runBarrel,bcuBarrelPrim,runBlockStreams,Netlist.sem,biplexBarrelRaw_run,bcurPort,bcurAt,
        bcbOutputs,bcbOut,bcbAt,bcbSyncDelay,bcbMux,Prim.stateful,ha]
  · have hq' : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by simp [ha] at hq; omega
    rcases hq' with rfl | rfl | rfl | rfl <;>
      simp [run,runBarrel,bcuBarrelPrim,runBlockStreams,Netlist.sem,biplexBarrelRaw_run,bcurPort,bcurAt,
        bcbOutputs,bcbOut,bcbAt,bcbSyncDelay,bcbValidDelay,bcbMux,Prim.stateful,ha]

/-- Every public port for all resolved storage choices, arbitrary legal input
histories, both modes/constants, and every strictly positive FFTSize. -/
theorem all_history_contract (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram : Bool) (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (run p bram ins T).size=(if p.async then 4 else 3) ∧
    (∀ q : Bool, ((run p bram ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none=
      some ⟨ty,outputData p hn bram ty rst en x y q t⟩) ∧
    ((run p bram ins T)[2]?.bind (·[t]?)).getD none=some (syncTV (outputSync p hn bram rst en t)) ∧
    (p.async=true → ((run p bram ins T)[3]?.bind (·[t]?)).getD none=
      some (syncTV (outputValid p bram en t))) := by
  exact ⟨output_size p bram ins T,(fun q => data_contract p hn bram ins T ty rst en x y H q t ht),
    sync_contract p hn bram ins T ty rst en x y H t ht,
    (fun ha => valid_contract p hn ha bram ins T ty rst en x y H t ht)⟩

theorem valid_event_identity (p : BiplexCplxUnscramblerP) (ha : p.async=true)
    (bram : Bool) (en : Nat → Bool) (s : Nat) :
    outputValid p bram en (s+validDelay p bram true+2)=en s := by
  change delayed 1 false (delayed (validDelay p bram true) false
    (BiplexCplxUnscrambler.childEnable p en)) (s+validDelay p bram true+2)=en s
  rw [show s+validDelay p bram true+2=(s+1+validDelay p bram true)+1 by omega,
    delayed_add,delayed_add]
  simp only [BiplexCplxUnscrambler.childEnable,ha,↓reduceIte,delayed_add]

theorem prefix_consistency (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (ins ins' : Array BcuStream) (T U : Nat) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (H' : InputPrefix p ins' U ty rst en x y)
    (t : Nat) (ht : t≤T) (hu : t≤U) :
    (run p bram ins T).size=(run p bram ins' U).size ∧
    ∀ q : Nat, q<(if p.async then 4 else 3) →
      ((run p bram ins T)[q]?.bind (·[t]?)).getD none=
        ((run p bram ins' U)[q]?.bind (·[t]?)).getD none := by
  constructor
  · rw [output_size,output_size]
  · intro q hq
    by_cases h0 : q=0
    · subst q
      exact (data_contract p hn bram ins T ty rst en x y H false t ht).trans
        (data_contract p hn bram ins' U ty rst en x y H' false t hu).symm
    by_cases h1 : q=1
    · subst q
      exact (data_contract p hn bram ins T ty rst en x y H true t ht).trans
        (data_contract p hn bram ins' U ty rst en x y H' true t hu).symm
    by_cases h2 : q=2
    · subst q
      exact (sync_contract p hn bram ins T ty rst en x y H t ht).trans
        (sync_contract p hn bram ins' U ty rst en x y H' t hu).symm
    have ha : p.async=true := by
      cases h : p.async
      · simp [h] at hq
        omega
      · rfl
    have h3 : q=3 := by simp [ha] at hq; omega
    subst q
    exact (valid_contract p hn ha bram ins T ty rst en x y H t ht).trans
      (valid_contract p hn ha bram ins' U ty rst en x y H' t hu).symm

/-- Exact left marker and public frame origin for the selected storage. -/
def reorderMarker (p : BiplexCplxUnscramblerP) (bram : Bool) (marker : Nat) : Nat :=
  marker+1+2^p.FFTSize+validDelay p bram false

def outputFrameStart (p : BiplexCplxUnscramblerP) (bram : Bool) (marker : Nat) : Nat :=
  reorderMarker p bram marker+2

theorem common_delay (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    validDelay p bram second =
      (if bram then if p.FFTSize-1 > 11 then 3 else 2 else 0) +
      (if p.FFTSize ≤ 2 then 2 else 1) + p.bramLatency := by
  cases second <;> by_cases h : p.FFTSize ≤ 2 <;> simp [validDelay,mapDelay,latency,h]

theorem latency_alignment (p : BiplexCplxUnscramblerP) (bram : Bool) :
    validDelay p bram false = validDelay p bram true := by rw [common_delay,common_delay]

theorem valid_alignment (p : BiplexCplxUnscramblerP) (bram : Bool) (en : Nat → Bool) :
    childValid p bram false en = childValid p bram true en := by
  unfold childValid
  rw [latency_alignment]

/-- The two reorder delays agree, so the left valid used by l0 also
qualifies the right valid port after the one-clock output barrel. -/
theorem outputSync_implies_valid (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (ha : p.async = true) (bram : Bool) (rst en : Nat → Bool) (t : Nat)
    (pulse : outputSync p hn bram rst en t = true) :
    outputValid p bram en t = true := by
  cases t with
  | zero => simp [outputSync, delayed] at pulse
  | succ t =>
    rw [outputSync, delayed_add, qualifiedSync, ha, Bool.not_true, Bool.false_or,
      valid_alignment] at pulse
    rw [outputValid, delayed_add]
    exact (Bool.and_eq_true_iff.mp pulse).2

/-- Equal pre-delays and post-delays feed identical retriggerable countdowns,
including held outputs across stalls. -/
theorem sync_alignment (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (rst en : Nat → Bool) (t : Nat) :
    childSync p hn bram false rst en t = childSync p hn bram true rst en t := by
  let c := fun b => cfg p hn bram b {w:=1,bool:=true} (childReset rst)
    (childEnable p en) (fun _ => 0)
  let d := (c true).o2P
  have heq : ∀ s, (c false).sdeCnt d s = (c true).sdeCnt d s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Reorder.HW.Cfg.sdeCnt,Reorder.HW.Cfg.sdeCnt,ih]
      rfl
  have hc : (c false).syncOut d (p.bramLatency+0) = (c true).syncOut d (p.bramLatency+0) := by
    unfold Reorder.HW.Cfg.syncOut
    simp only [heq]
  unfold childSync
  by_cases h : p.FFTSize ≤ 2
  · have hd : (c false).o1P = d := by
      simp [d,c,cfg,bcuReorderCfg,Reorder.HW.Cfg.o1P,Reorder.HW.Cfg.o2P,mapDelay,h]
      omega
    simp only [h, and_true, ite_true, Bool.true_eq_false, ite_false]
    change (c false).syncOut (c false).o1P (p.bramLatency+0) t = _
    rw [hd,hc]
    rfl
  · have hd : (c false).o2P = d := by
      simp [d,c,cfg,bcuReorderCfg,Reorder.HW.Cfg.o2P,mapDelay,h]
    simp only [h, and_false, ite_false]
    change (c false).syncOut (c false).o2P (p.bramLatency+0) t = _
    rw [hd,hc]
    rfl

theorem physical_alignment (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (H : InputPrefix p ins T ty rst en x y) (t : Nat) (ht : t≤T) :
    (bcurAt (runReorder p bram ins T false) T 0)[t]?.getD none =
      (bcurAt (runReorder p bram ins T true) T 0)[t]?.getD none ∧
    (bcurAt (runReorder p bram ins T false) T 1)[t]?.getD none =
      (bcurAt (runReorder p bram ins T true) T 1)[t]?.getD none := by
  rw [child_sync_contract p hn bram false ins T ty rst en x y H t ht,
      child_sync_contract p hn bram true ins T ty rst en x y H t ht,
      child_valid_contract p hn bram false ins T ty rst en x y H t ht,
      child_valid_contract p hn bram true ins T ty rst en x y H t ht,
      valid_alignment,sync_alignment]
  exact ⟨rfl,rfl⟩

theorem child_valid_service (p : BiplexCplxUnscramblerP) (bram : Bool) (en : Nat → Bool)
    (marker T t : Nat) (S : Service p en marker T)
    (hm : marker+1+validDelay p bram false≤t) (ht : t≤T) :
    childValid p bram false en t=true := by
  have h := child_enable_service p en marker T (t-validDelay p bram false) S (by omega) (by omega)
  simpa [childValid,delayed,show validDelay p bram false≤t by omega] using h

theorem small_left_service_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (hsz : p.FFTSize≤2) (bram : Bool) (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat)
    (marker T frame : Nat) (j : Fin (2^p.FFTSize))
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u)
    (S : Service p en marker T)
    (ht : reorderMarker p bram marker+1+frame*2^p.FFTSize+j.val≤T) :
    childData p hn bram false ty rst en x y
      (reorderMarker p bram marker+1+frame*2^p.FFTSize+j.val)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p marker frame x y) j.val false := by
  let c := cfg p hn bram false ty (childReset rst) (childEnable p en)
    (bcuBarrelBits p rst en x y false)
  let start := marker+2+frame*2^p.FFTSize+j.val
  have hN : 0<2^p.FFTSize := pow_pos (by decide) _
  have hlat : c.o1D=validDelay p bram false := by
    simp [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.o1D,Reorder.HW.Cfg.o1P,validDelay,hsz]
    omega
  have htime : reorderMarker p bram marker+1+frame*2^p.FFTSize+j.val=
      start+2^p.FFTSize+c.o1D := by
    rw [hlat]
    simp only [reorderMarker,start]
    omega
  have hena : ∀ u, start≤u → u<start+2^p.FFTSize → c.en u=true := by
    intro u hu hut
    apply child_enable_service p en marker T u S
    · dsimp [start] at hu
      omega
    · rw [htime] at ht
      omega
  have hh := history_serviced (c.din 0) c.en start (2^p.FFTSize) (2^p.FFTSize-1) (by omega) hena
  have heq : start+2^p.FFTSize-1-(2^p.FFTSize-1)=start := by omega
  rw [heq] at hh
  simp only [childData,hsz,and_true,ite_true]
  change c.o1Dout 0 _=_
  rw [htime,(c.o1_delay 0 (start+2^p.FFTSize)).2,hh]
  simp only [Option.getD_some]
  have hbound : start≤T := by rw [htime] at ht; omega
  exact barrel_service_frame p hn rst en x y marker T frame j.val j.isLt hr
    (fun ha u hu hut => S.enable ha u (by omega) hut) false hbound

theorem order_two_service_frame (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (bram second : Bool) (ho : ¬(second=false ∧ p.FFTSize≤2)) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat) (marker T frame : Nat) (j : Fin (2^p.FFTSize))
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u) (S : Service p en marker T)
    (ht : (marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+validDelay p bram second≤T) :
    childData p hn bram second ty rst en x y
      ((marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+validDelay p bram second)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p marker frame x y)
        (biplexReorderIndex (p.FFTSize-1) second j.val) second := by
  let c := cfg p hn bram second ty (childReset rst) (childEnable p en)
    (bcuBarrelBits p rst en x y second)
  have hN : 2≤2^p.FFTSize :=
    le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hlat : c.o2D=validDelay p bram second := by
    simp [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.o2D,Reorder.HW.Cfg.o2P,validDelay,ho]
  have hreset : c.sync (marker+1)=true := by
    simpa [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.sync,syncImpulse] using
      child_reset_service rst marker T (marker+1) hr (Nat.le_refl _) (by omega)
  have hsync : ∀ u, marker+1<u → u≤T → c.sync u=false := by
    intro u hu hut
    simpa [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.sync,syncImpulse,show u≠marker+1 by omega] using
      child_reset_service rst marker T u hr (by omega) hut
  have hena : ∀ u, marker+1<u → u≤T → c.en u=true := by
    intro u hu hut
    exact child_enable_service p en marker T u S (by omega) hut
  have h := reorderO2_history_frame c hN (bcuPermutation p hn second) rfl
    (bcuPermutation_mul_self p hn second) rfl (marker+1) T hreset hsync hena frame j (by omega)
  simp only [childData,ite_eq_right ho]
  change c.o2Dout 0 _=_
  rw [←hlat,h.2 0]
  have hi : biplexReorderIndex (p.FFTSize-1) second j.val<2^p.FFTSize := by
    simpa [show p.FFTSize-1+1=p.FFTSize by omega] using
      biplexReorderIndex_lt (p.FFTSize-1) second j.val
  have hbound : marker+2+frame*2^p.FFTSize+
      biplexReorderIndex (p.FFTSize-1) second j.val≤T := by
    rw [Nat.add_mul,Nat.one_mul] at ht
    omega
  simpa [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.din,bcuPermutation_val,
    show marker+1+1=marker+2 by omega] using
    barrel_service_frame p hn rst en x y marker T frame _ hi hr
      (fun ha u hu hut => S.enable ha u (by omega) hut) second hbound

theorem small_child_sync_service (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (hsz : p.FFTSize≤2) (bram : Bool) (rst en : Nat → Bool) (marker T t : Nat)
    (hr : ∀ u, marker≤u → u≤T → rst u=syncImpulse marker u) (S : Service p en marker T)
    (hm : reorderMarker p bram marker≤t) (ht : t≤T) :
    childSync p hn bram false rst en t=syncImpulse (reorderMarker p bram marker) t := by
  let c := cfg p hn bram false {w:=1,bool:=true} (childReset rst) (childEnable p en) (fun _ => 0)
  have hs : ∀ u, marker+1≤u → u≤T → c.sync u=decide (u=marker+1) := by
    intro u hu hut
    simpa [c,cfg,bcuReorderCfg,Reorder.HW.Cfg.sync,syncImpulse] using
      child_reset_service rst marker T u hr hu hut
  have he : ∀ u, marker+1≤u → u≤T → c.en u=true := by
    intro u hu hut
    exact child_enable_service p en marker T u S hu hut
  have hlat : (marker+1)+2^p.FFTSize+c.o1P+(c.bl+c.fl)=reorderMarker p bram marker := by
    simp [reorderMarker,validDelay,hsz,c,cfg,bcuReorderCfg,Reorder.HW.Cfg.o1P]
    omega
  have h := reorderSyncOut_history c (marker+1) c.o1P (c.bl+c.fl) T t hs he
    (by rw [hlat]; exact hm) ht
  rw [hlat] at h
  simpa [childSync,hsz,Reorder.HW.Cfg.o1SyncOut,c,syncImpulse] using h


theorem params_eq (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    params p bram second =
      reorderSyncParams (bcuMap p second) (mapDelay p bram second) p.bramLatency 0 bram := rfl

theorem primitive_eq (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    primitive p bram second =
      .lib "casper_library_reorder/reorder"
        [("map",mat2str (bcuMap p second)),("bram_latency",toString p.bramLatency),
          ("map_latency",toString (mapDelay p bram second)),("bram_map",Prim.onOff bram)]
        3 3 (Netlist.sem 64 (reorder (params p bram second))) := rfl

theorem drawing_eq (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    drawing p bram second =
      if second=false ∧ p.FFTSize≤2 then
        reorderSyncO1Raw (bcuMap p second) (mapDelay p bram second) p.bramLatency 0
      else reorderSyncO2Raw (bcuMap p second) (mapDelay p bram second) p.bramLatency 0 bram := rfl

theorem runReorder_eq (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) (second : Bool) :
    runReorder p bram ins T second =
      let b := bcurBarrel0 p ins T
      let en := if p.async then bcurAt b T 3 else bcurAt (bcurEnableConst p ins T) T 0
      runBlockStreams ins T (primitive p bram second)
        [bcurAt b T 0,en,bcurAt b T (if second then 2 else 1)] := rfl

theorem runCounter_eq (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) :
    runCounter p bram ins T =
      let r := runReorder p bram ins T false
      runBlockStreams ins T (bcuCounter p)
        ([runMarker p bram ins T] ++ if p.async then [bcurAt r T 1] else []) := rfl

theorem runBarrel_eq (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) :
    runBarrel p bram ins T =
      let a := runReorder p bram ins T false
      let b := runReorder p bram ins T true
      runBlockStreams ins T (bcuBarrelPrim p)
        ([bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T)
            (runCounter p bram ins T))) T 0,
          runMarker p bram ins T,bcurAt a T 2,bcurAt b T 2] ++
          if p.async then [bcurAt b T 1] else []) := rfl

theorem run_eq (p : BiplexCplxUnscramblerP) (bram : Bool)
    (ins : Array BcuStream) (T : Nat) :
    run p bram ins T =
      let b := runBarrel p bram ins T
      #[bcurAt (bcurPort ins T 1 b 1) T 0,bcurAt (bcurPort ins T 2 b 2) T 0,
        bcurAt (bcurPort ins T 3 b 0) T 0] ++
      if p.async then #[bcurAt (bcurPort ins T 4 b 3) T 0] else #[] := rfl

theorem cfg_eq (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (ty : Ty) (rst en : Nat → Bool) (data : Nat → Nat) :
    cfg p hn bram second ty rst en data =
      {bcuReorderCfg p hn second ty rst en data with ml := mapDelay p bram second} := rfl

theorem validDelay_eq (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    validDelay p bram second =
      mapDelay p bram second+(if second=false ∧ p.FFTSize≤2 then 2 else 1)+p.bramLatency := rfl

theorem childValid_eq (p : BiplexCplxUnscramblerP) (bram second : Bool) (en : Nat → Bool) :
    childValid p bram second en =
      delayed (validDelay p bram second) false (BiplexCplxUnscrambler.childEnable p en) := rfl

theorem childData_eq (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat) (t : Nat) :
    childData p hn bram second ty rst en x y t =
      let c := cfg p hn bram second ty (childReset rst) (childEnable p en)
        (bcuBarrelBits p rst en x y second)
      if second=false ∧ p.FFTSize≤2 then c.o1Dout 0 t else c.o2Dout 0 t := rfl

theorem childSync_eq (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram second : Bool)
    (rst en : Nat → Bool) (t : Nat) :
    childSync p hn bram second rst en t =
      let c := cfg p hn bram second {w:=1,bool:=true} (childReset rst) (childEnable p en) (fun _ => 0)
      if second=false ∧ p.FFTSize≤2 then c.o1SyncOut t else c.o2SyncOut t := rfl

theorem outputData_eq (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (ty : Ty) (rst en : Nat → Bool) (x y : Nat → Nat) (q : Bool) :
    outputData p hn bram ty rst en x y q =
      bcuBarrelBits p (qualifiedSync p hn bram rst en) (childValid p bram false en)
        (childData p hn bram false ty rst en x y) (childData p hn bram true ty rst en x y) q := rfl

theorem outputSync_eq (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) (bram : Bool)
    (rst en : Nat → Bool) :
    outputSync p hn bram rst en = delayed 1 false (qualifiedSync p hn bram rst en) := rfl

theorem outputValid_eq (p : BiplexCplxUnscramblerP) (bram : Bool) (en : Nat → Bool) :
    outputValid p bram en =
      delayed 1 false (childValid p bram true en) := rfl

theorem reorderMarker_eq (p : BiplexCplxUnscramblerP) (bram : Bool) (marker : Nat) :
    reorderMarker p bram marker =
      marker+1+2^p.FFTSize+validDelay p bram false := rfl

theorem outputFrameStart_eq (p : BiplexCplxUnscramblerP) (bram : Bool) (marker : Nat) :
    outputFrameStart p bram marker =
      reorderMarker p bram marker+2 := rfl

end Casper.BiplexCplxUnscrambler.Storage
