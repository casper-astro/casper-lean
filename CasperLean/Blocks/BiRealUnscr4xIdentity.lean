import CasperLean.Blocks.BiRealUnscr4xContract
import CasperLean.Blocks.ReorderFamilyDelivery
import CasperLean.Blocks.ReorderFamilyTwoService

/-!
End-to-end input ancestry for the source circuit. Ghost identities follow the
actual RAM origins, the enabled FIFO histories, both registered mux operands,
both Hilbert contributions, and the final mirror selection. They never compare
payloads. `none` means that a full pair of original input events has not been
established (in particular, a startup cell may still contribute); it is not a
physical validity signal. The unconditional numerical contract remains valid
at those clocks. A `some` certificate derives the numerical output from two
original admitted input events, rather than assuming a desired FFT permutation.
-/
namespace Casper.BiRealUnscr4x.Identity


structure InputEvent where
  odd : Bool
  clock : Nat
  deriving DecidableEq, Repr

structure PairEvents where
  left : InputEvent
  right : InputEvent
  deriving DecidableEq, Repr

structure ComponentEvents where
  pair : PairEvents
  second : Bool
  deriving DecidableEq, Repr

structure PublicEvents where
  mirror : CasperLean.MirrorSpectrumFull.Origin
  component : ComponentEvents
  deriving DecidableEq, Repr

def frontConfig (c : Config) (odd : Bool) : Casper.ReorderFamily.Resolved := if odd then c.odd else c.even

def inputValue (c : Config) (x : Inputs) (e : InputEvent) : Nat :=
  (Casper.ReorderFamily.encodeData (frontConfig c e.odd)
    (busWord c (if e.odd then x.odd e.clock else x.even e.clock))).bits

def pairValue (c : Config) (x : Inputs) (p : PairEvents) : Nat × Nat :=
  hilbertPairSpec c.hilbert (inputValue c x p.left) (inputValue c x p.right)

def componentValue (c : Config) (x : Inputs) (p : ComponentEvents) : Nat :=
  if p.second then (pairValue c x p.pair).2 else (pairValue c x p.pair).1

def Admitted (c : Config) (x : Inputs) (p : PairEvents) : Prop :=
  inputEnable c x p.left.clock = true ∧ inputEnable c x p.right.clock = true

def clockOrigin (delay t : Nat) : Option Nat :=
  if delay ≤ t then some (t - delay) else none

theorem bind_some {α β : Type} (o : Option α) (f : α → Option β) (b : β)
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem map_some {α β : Type} (o : Option α) (f : α → β) (b : β)
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

theorem clockOrigin_eq (d t s : Nat) (h : clockOrigin d t = some s) :
    d ≤ t ∧ t - d = s := by
  unfold clockOrigin at h
  split at h
  next hd => exact ⟨hd, Option.some.inj h⟩
  next => cases h

theorem clockOrigin_value {α : Type} (d t s : Nat) (z : α) (x : Nat → α)
    (h : clockOrigin d t = some s) : Controls.tap d z x t = x s := by
  obtain ⟨hd, hs⟩ := clockOrigin_eq d t s h
  simp [Controls.tap_correct, Controls.tapSpec, hd, hs]

theorem encoded_lane (c : Config) (r : Casper.ReorderFamily.Resolved) (data : Casper.ReorderFamily.LaneData)
    (lane : Nat) (hl : lane < r.lanes) :
    (((List.range r.lanes).map (Casper.ReorderFamily.encodeLanes r data))[lane]?.getD (busWord c 0)).bits =
      (Casper.ReorderFamily.encodeData r (data lane)).bits := by
  simp [List.getElem?_map, List.getElem?_range, hl, Casper.ReorderFamily.encodeLanes]

def frontData (c : Config) (x : Inputs) (odd : Bool) (t : Nat) : Nat :=
  reorderBits c (if odd then (front c x).odd else (front c x).even) 0 t

def frontIdentity (c : Config) (x : Inputs) (odd : Bool) (t : Nat) : Option InputEvent :=
  ((Casper.ReorderFamily.circuitAt (frontConfig c odd) (reorderInput c x odd) (zeroMemory c) t).origin).map
    (fun s => ⟨odd, s⟩)

theorem frontIdentity_correct (c : Config) (x : Inputs) (odd : Bool) (t : Nat)
    (e : InputEvent) (h : frontIdentity c x odd t = some e) :
    inputEnable c x e.clock = true ∧ frontData c x odd t = inputValue c x e := by
  obtain ⟨s, ho, he⟩ := map_some _ _ _ h
  subst e
  have delivered := Casper.ReorderFamily.output_has_input_event (frontConfig c odd)
    (reorderInput c x odd) (zeroMemory c) t s ho
  have positive : 0 < (frontConfig c odd).lanes := by
    cases odd with
    | false => exact (Casper.ReorderFamily.resolve_wellFormed _ _ c.evenResolved).1.2.2.1
    | true => exact (Casper.ReorderFamily.resolve_wellFormed _ _ c.oddResolved).1.2.2.1
  refine ⟨delivered.1, ?_⟩
  have outputEq : frontData c x odd t =
      (((Casper.ReorderFamily.circuitAt (frontConfig c odd) (reorderInput c x odd) (zeroMemory c) t).data)[0]?.getD
        (busWord c 0)).bits := by cases odd <;> rfl
  rw [outputEq, delivered.2, encoded_lane c _ _ 0 positive]
  rfl

theorem frontConfig_resolved (c : Config) (odd : Bool) :
    Casper.ReorderFamily.resolve
      (reorderRaw c.raw (if odd then MapKind.odd else MapKind.even)) =
        .ready (frontConfig c odd) := by
  cases odd with
  | false => exact c.evenResolved
  | true => exact c.oddResolved

/-- Identity-map branches deliver every original input under continuous input
service. Sync is arbitrary, and the fill/latency bound is explicit. -/
theorem front_identity_progress (c : Config) (x : Inputs) (odd : Bool)
    (mode : (frontConfig c odd).mode = .identity)
    (service : ∀ t, inputEnable c x t = true) (event : Nat) :
    frontIdentity c x odd
      (Casper.ReorderFamily.inputDelay (frontConfig c odd) +
        Casper.ReorderFamily.frameLength (frontConfig c odd) + event +
        (frontConfig c odd).readLatency) = some ⟨odd, event⟩ := by
  have delivered := Casper.ReorderFamily.resolved_identity_continuous_delivery
    _ (frontConfig c odd) (frontConfig_resolved c odd) mode
    (reorderInput c x odd) (zeroMemory c) service event
  dsimp only at delivered
  simp [frontIdentity, delivered.1]

/-- The alternating involution branches deliver every original input under
continuous service with quiet input sync. Source resolution discharges the map
range, involution and pipeline facts; none is an output-side assumption. -/
theorem front_involution_progress (c : Config) (x : Inputs) (odd : Bool)
    (mode : (frontConfig c odd).mode = .inplaceTwo)
    (service : ∀ t, inputEnable c x t = true) (quiet : ∀ t, x.sync t = false)
    (event : Nat) :
    ∃ t, frontIdentity c x odd t = some ⟨odd, event⟩ := by
  obtain ⟨t, ho, _, _⟩ := Casper.ReorderFamily.resolved_two_continuous_every_event
    _ (frontConfig c odd) (frontConfig_resolved c odd) mode
    (reorderInput c x odd) (zeroMemory c) service quiet event
  exact ⟨t, by simp [frontIdentity, ho]⟩

def operandIdentity (c : Config) (x : Inputs) (operand : Operand) (t : Nat) : Option InputEvent :=
  match operand with
  | .even => frontIdentity c x false t
  | .delayedOdd => (Controls.holdOrigin 1 (oddEnable c (front c x)) t).bind
      (frontIdentity c x true)

theorem operandIdentity_correct (c : Config) (x : Inputs) (operand : Operand)
    (t : Nat) (e : InputEvent) (h : operandIdentity c x operand t = some e) :
    inputEnable c x e.clock = true ∧
      readOperand (front c x) c (execute c x).muxes.oddDelay operand t = inputValue c x e := by
  cases operand with
  | even => exact frontIdentity_correct c x false t e h
  | delayedOdd =>
    obtain ⟨s, ho, he⟩ := bind_some _ _ _ h
    have source := frontIdentity_correct c x true s e he
    refine ⟨source.1, ?_⟩
    change Controls.holdDelay 1 0 (oddEnable c (front c x))
      (reorderBits c (front c x).odd 0) t = _
    rw [Controls.holdDelay_origin_value 1 t s 0 _ _ ho]
    exact source.2

def muxIdentity (c : Config) (x : Inputs) (k : Stream) (t : Nat) : Option InputEvent :=
  (clockOrigin (muxPath k).register t).bind fun s =>
    operandIdentity c x
      (if selector c (execute c x).muxes.count (muxPath k).compare s
       then (muxPath k).high else (muxPath k).low) s

theorem muxIdentity_correct (c : Config) (x : Inputs) (k : Stream) (t : Nat)
    (e : InputEvent) (h : muxIdentity c x k t = some e) :
    inputEnable c x e.clock = true ∧ (execute c x).muxes.mux t k = inputValue c x e := by
  obtain ⟨s, ho, he⟩ := bind_some _ _ _ h
  have source := operandIdentity_correct c x _ s e he
  refine ⟨source.1, ?_⟩
  change Controls.tap (muxPath k).register 0 (fun q =>
    readOperand (front c x) c (execute c x).muxes.oddDelay
      (if selector c (execute c x).muxes.count (muxPath k).compare q
       then (muxPath k).high else (muxPath k).low) q) t = _
  rw [clockOrigin_value _ t s _ _ ho]
  exact source.2

def pairOptions (a b : Option InputEvent) : Option PairEvents :=
  a.bind fun left => b.map fun right => ⟨left, right⟩

theorem pairOptions_some (a b : Option InputEvent) (p : PairEvents)
    (h : pairOptions a b = some p) : a = some p.left ∧ b = some p.right := by
  obtain ⟨l, hl, hp⟩ := bind_some _ _ _ h
  obtain ⟨r, hr, he⟩ := map_some _ _ _ hp
  subst p
  exact ⟨hl, hr⟩

def arithmeticPorts (second : Bool) : Stream × Stream := if second then (2, 3) else (0, 1)
def arithmeticData (c : Config) (x : Inputs) (second : Bool) (t : Nat) : Nat × Nat :=
  if second then (execute c x).hilberts.second t else (execute c x).hilberts.first t

def arithmeticIdentity (c : Config) (x : Inputs) (second : Bool) (t : Nat) : Option PairEvents :=
  (clockOrigin (childLatency c) t).bind fun s =>
    pairOptions (muxIdentity c x (arithmeticPorts second).1 s)
      (muxIdentity c x (arithmeticPorts second).2 s)

theorem arithmeticData_eq (c : Config) (x : Inputs) (second : Bool) (t : Nat) :
    arithmeticData c x second t = arithmeticPipe c
      (fun s => (execute c x).muxes.mux s (arithmeticPorts second).1)
      (fun s => (execute c x).muxes.mux s (arithmeticPorts second).2) t := by
  cases second <;> rfl

theorem arithmeticIdentity_correct (c : Config) (x : Inputs) (second : Bool)
    (t : Nat) (p : PairEvents) (h : arithmeticIdentity c x second t = some p) :
    Admitted c x p ∧ arithmeticData c x second t = pairValue c x p := by
  obtain ⟨s, ho, hp⟩ := bind_some _ _ _ h
  obtain ⟨hl, hr⟩ := pairOptions_some _ _ p hp
  have left := muxIdentity_correct c x _ s p.left hl
  have right := muxIdentity_correct c x _ s p.right hr
  obtain ⟨hd, hs⟩ := clockOrigin_eq _ t s ho
  refine ⟨⟨left.1, right.1⟩, ?_⟩
  rw [arithmeticData_eq, arithmeticPipe_correct]
  simp [arithmeticSpecification, hd, hs, left.2, right.2, pairValue]

def fanoutLatency (c : Config) : Nat := if asynchronous c.raw then 1 else 0
def fanoutData (c : Config) (x : Inputs) (second : Bool) (t : Nat) : Nat × Nat :=
  if second then (execute c x).hilberts.secondFanout t else (execute c x).hilberts.firstFanout t
def fanoutIdentity (c : Config) (x : Inputs) (second : Bool) (t : Nat) : Option PairEvents :=
  (clockOrigin (fanoutLatency c) t).bind (arithmeticIdentity c x second)

theorem fanoutData_eq (c : Config) (x : Inputs) (second : Bool) (t : Nat) :
    fanoutData c x second t = Controls.tap (fanoutLatency c) (0, 0)
      (arithmeticData c x second) t := by
  have h : fanoutData c x second t =
      (if asynchronous c.raw then Controls.tap 1 (0, 0) (arithmeticData c x second) t
       else arithmeticData c x second t) := by
    cases second <;> simp only [fanoutData, arithmeticData, Bool.false_eq_true, ↓reduceIte]
    · change (if asynchronous c.raw then Controls.tap 1 (0, 0) _ else _) t = _
      cases ha : asynchronous c.raw <;> rfl
    · change (if asynchronous c.raw then Controls.tap 1 (0, 0) _ else _) t = _
      cases ha : asynchronous c.raw <;> rfl
  rw [h]
  cases ha : asynchronous c.raw <;> simp [fanoutLatency, ha, Controls.tap]

theorem fanoutIdentity_correct (c : Config) (x : Inputs) (second : Bool) (t : Nat)
    (p : PairEvents) (h : fanoutIdentity c x second t = some p) :
    Admitted c x p ∧ fanoutData c x second t = pairValue c x p := by
  obtain ⟨s, ho, hp⟩ := bind_some _ _ _ h
  have source := arithmeticIdentity_correct c x second s p hp
  refine ⟨source.1, ?_⟩
  rw [fanoutData_eq, clockOrigin_value _ t s _ _ ho]
  exact source.2

def delayedIdentity (c : Config) (x : Inputs) (t : Nat) : Option PairEvents :=
  (Controls.holdOrigin (halfSize c.raw) (halfEnable c (execute c x).hilberts) t).bind
    (fanoutIdentity c x false)

theorem delayedIdentity_correct (c : Config) (x : Inputs) (t : Nat)
    (p : PairEvents) (h : delayedIdentity c x t = some p) :
    Admitted c x p ∧ (execute c x).delays.first t = pairValue c x p := by
  obtain ⟨s, ho, hp⟩ := bind_some _ _ _ h
  have source := fanoutIdentity_correct c x false s p hp
  refine ⟨source.1, ?_⟩
  change Controls.holdDelay (halfSize c.raw) (0, 0) (halfEnable c (execute c x).hilberts)
    (execute c x).hilberts.firstFanout t = _
  rw [Controls.holdDelay_origin_value _ t s _ _ _ ho]
  exact source.2

def directIdentity (c : Config) (x : Inputs) (k : Stream) (t : Nat) : Option ComponentEvents :=
  if k.val = 0 then (delayedIdentity c x t).map (fun p => ⟨p, false⟩)
  else if k.val = 1 then (delayedIdentity c x t).map (fun p => ⟨p, true⟩)
  else if k.val = 2 then (fanoutIdentity c x true t).map (fun p => ⟨p, false⟩)
  else (fanoutIdentity c x true t).map (fun p => ⟨p, true⟩)

theorem directIdentity_correct (c : Config) (x : Inputs) (k : Stream) (t : Nat)
    (p : ComponentEvents) (h : directIdentity c x k t = some p) :
    Admitted c x p.pair ∧
      directBus (execute c x).delays (execute c x).hilberts k t = componentValue c x p := by
  unfold directIdentity at h
  split at h
  next hk =>
    obtain ⟨q, hq, hp⟩ := map_some _ _ _ h
    subst p
    have source := delayedIdentity_correct c x t q hq
    exact ⟨source.1, by simp [directBus, hk, componentValue, source.2]⟩
  next hk0 =>
    split at h
    next hk =>
      obtain ⟨q, hq, hp⟩ := map_some _ _ _ h
      subst p
      have source := delayedIdentity_correct c x t q hq
      exact ⟨source.1, by simp [directBus, hk0, hk, componentValue, source.2]⟩
    next hk1 =>
      split at h
      next hk =>
        obtain ⟨q, hq, hp⟩ := map_some _ _ _ h
        subst p
        have source := fanoutIdentity_correct c x true t q hq
        refine ⟨source.1, ?_⟩
        simpa [directBus, hk0, hk1, hk, componentValue, fanoutData]
          using (congrArg Prod.fst source.2)
      next hk2 =>
        obtain ⟨q, hq, hp⟩ := map_some _ _ _ h
        subst p
        have source := fanoutIdentity_correct c x true t q hq
        refine ⟨source.1, ?_⟩
        simpa [directBus, hk0, hk1, hk2, componentValue, fanoutData]
          using (congrArg Prod.snd source.2)

def reverseValue (c : Config) (x : Inputs) (p : ComponentEvents) : Nat :=
  (Casper.ReorderFamily.encodeData c.output (busWord c (componentValue c x p))).bits

def reverseIdentity (c : Config) (x : Inputs) (k : Stream) (t : Nat) : Option ComponentEvents :=
  if k.val < c.output.lanes then
    (((execute c x).reverse.output t).origin).bind (fun s => directIdentity c x k s)
  else none

theorem reverseIdentity_correct (c : Config) (x : Inputs) (k : Stream) (t : Nat)
    (p : ComponentEvents) (h : reverseIdentity c x k t = some p) :
    Admitted c x p.pair ∧ reorderBits c (execute c x).reverse k.val t = reverseValue c x p := by
  unfold reverseIdentity at h
  split at h
  next hk =>
    obtain ⟨s, ho, hp⟩ := bind_some _ _ _ h
    have source := directIdentity_correct c x k s p hp
    have delivered := Casper.ReorderFamily.output_has_input_event c.output
      (reverseInput c (execute c x).delays (execute c x).hilberts) (zeroMemory c) t s ho
    refine ⟨source.1, ?_⟩
    change (((Casper.ReorderFamily.circuitAt c.output
      (reverseInput c (execute c x).delays (execute c x).hilberts) (zeroMemory c) t).data)[k.val]?.getD
        (busWord c 0)).bits = _
    rw [delivered.2, encoded_lane c _ _ k.val hk]
    change (Casper.ReorderFamily.encodeData c.output (busWord c
      (directBus (execute c x).delays (execute c x).hilberts k s))).bits = _
    rw [source.2]
    rfl
  next => cases h

def reorderedIdentity (c : Config) (x : Inputs) (k : Stream) (t : Nat) : Option ComponentEvents :=
  (Controls.holdOrigin 1 (reverseEnable c (execute c x).reverse) t).bind
    (reverseIdentity c x k)

theorem reorderedIdentity_correct (c : Config) (x : Inputs) (k : Stream) (t : Nat)
    (p : ComponentEvents) (h : reorderedIdentity c x k t = some p) :
    Admitted c x p.pair ∧
      (mirrorInputs c (execute c x).delays (execute c x).hilberts (execute c x).reverse).reordered t k =
        reverseValue c x p := by
  obtain ⟨s, ho, hp⟩ := bind_some _ _ _ h
  have source := reverseIdentity_correct c x k s p hp
  refine ⟨source.1, ?_⟩
  change Controls.holdDelay 1 0 (reverseEnable c (execute c x).reverse)
    (reorderBits c (execute c x).reverse k.val) t = _
  rw [Controls.holdDelay_origin_value 1 t s 0 _ _ ho]
  exact source.2

def mirrorEventValue (c : CasperLean.MirrorSpectrumFull.Circuit) (w : CasperLean.MirrorSpectrumFull.InputWidths) (x : CasperLean.MirrorSpectrumFull.Inputs)
    (o : CasperLean.MirrorSpectrumFull.Origin) : Except Nat Nat :=
  (match o.side with
  | .direct => Except.ok (CasperLean.MirrorSpectrumFull.cropMSB (w.direct o.stream) c.totalWidth (x.direct o.clock o.stream))
  | .reordered => CasperLean.MirrorSpectrumFull.conjSpec (w.reordered o.stream) c (x.reordered o.clock o.stream)).map
    (fun bits => bits % 2 ^ c.totalWidth)

theorem mirror_origin_value (c : CasperLean.MirrorSpectrumFull.Circuit) (hc : c.Valid) (w : CasperLean.MirrorSpectrumFull.InputWidths)
    (x : CasperLean.MirrorSpectrumFull.Inputs) (k : CasperLean.MirrorSpectrumFull.Stream) (t : Nat) (o : CasperLean.MirrorSpectrumFull.Origin)
    (h : ((CasperLean.MirrorSpectrumFull.run c w x t).data k).origin = some o) :
    ((CasperLean.MirrorSpectrumFull.run c w x t).data k).value = mirrorEventValue c w x o := by
  rw [CasperLean.MirrorSpectrumFull.complete_contract c hc] at h ⊢
  change (CasperLean.MirrorSpectrumFull.dataSpec c w x k t).origin = some o at h
  change (CasperLean.MirrorSpectrumFull.dataSpec c w x k t).value = _
  cases t with
  | zero => simp [CasperLean.MirrorSpectrumFull.dataSpec, CasperLean.MirrorSpectrumFull.initialDatum] at h
  | succ t =>
    cases hs : CasperLean.MirrorSpectrumFull.selectionSpec c x t with
    | false =>
      simp only [CasperLean.MirrorSpectrumFull.dataSpec, hs, Bool.false_eq_true, ↓reduceIte, CasperLean.MirrorSpectrumFull.normalizeDatum] at h ⊢
      unfold CasperLean.MirrorSpectrumFull.directSpec at h ⊢
      split at h
      next hd =>
        have ho : (⟨t - c.directLatency, k, .direct⟩ : CasperLean.MirrorSpectrumFull.Origin) = o := Option.some.inj h
        subst o
        simp [hd, mirrorEventValue]
      next hd => simp [CasperLean.MirrorSpectrumFull.initialDatum] at h
    | true =>
      simp only [CasperLean.MirrorSpectrumFull.dataSpec, hs, ↓reduceIte, CasperLean.MirrorSpectrumFull.normalizeDatum] at h ⊢
      unfold CasperLean.MirrorSpectrumFull.reorderedSpec at h ⊢
      split at h
      next hd =>
        have ho : (⟨t - c.child.latency, k, .reordered⟩ : CasperLean.MirrorSpectrumFull.Origin) = o := Option.some.inj h
        subst o
        simp [hd, mirrorEventValue]
      next hd => simp [CasperLean.MirrorSpectrumFull.initialDatum] at h

def publicIdentity (c : Config) (x : Inputs) (k : Stream) (t : Nat) : Option PublicEvents :=
  (((run c x t).data k).origin).bind fun o =>
    (match o.side with
    | .direct => directIdentity c x o.stream o.clock
    | .reordered => reorderedIdentity c x o.stream o.clock).map fun p => ⟨o, p⟩

def publicValue (c : Config) (x : Inputs) (p : PublicEvents) : Except Nat Nat :=
  (match p.mirror.side with
  | .direct => Except.ok (CasperLean.MirrorSpectrumFull.cropMSB (busWidth c) c.mirror.totalWidth (componentValue c x p.component))
  | .reordered => CasperLean.MirrorSpectrumFull.conjSpec (busWidth c) c.mirror (reverseValue c x p.component)).map
    (fun bits => bits % 2 ^ c.mirror.totalWidth)

/-- Every fully identified public word is computed from the recorded two
original admitted input events, with all arithmetic and packing transformations
retained. The identity can distinguish equal-valued input events. -/
theorem publicIdentity_correct (c : Config) (x : Inputs) (k : Stream) (t : Nat)
    (p : PublicEvents) (h : publicIdentity c x k t = some p) :
    Admitted c x p.component.pair ∧ p.mirror.stream = k ∧
      ((run c x t).data k).value = publicValue c x p := by
  obtain ⟨o, ho, hp⟩ := bind_some _ _ _ h
  obtain ⟨q, hq, he⟩ := map_some _ _ _ hp
  subst p
  have stream := (output_event_origin c x k t o ho).1
  have payload := mirror_origin_value c.mirror (child_obligations c).2.2.2.2 (mirrorWidths c)
    (mirrorInputs c (execute c x).delays (execute c x).hilberts (execute c x).reverse) k t o ho
  change ((run c x t).data k).value = _ at payload
  cases side : o.side with
  | direct =>
    have source := directIdentity_correct c x o.stream o.clock q (by simpa [side] using hq)
    refine ⟨source.1, stream, ?_⟩
    simpa [publicValue, mirrorEventValue, side, mirrorWidths, mirrorInputs, source.2]
      using payload
  | reordered =>
    have source := reorderedIdentity_correct c x o.stream o.clock q (by simpa [side] using hq)
    refine ⟨source.1, stream, ?_⟩
    simpa [publicValue, mirrorEventValue, side, mirrorWidths, source.2] using payload

/-- The complete route identity includes its actual final-mux source clock.
It cannot name two different public events. This does not assert that two
Hilbert contributions, or all input events under arbitrary resets, are unique. -/
theorem publicIdentity_no_duplication (c : Config) (x : Inputs) (i j : Stream)
    (t u : Nat) (p : PublicEvents)
    (ht : publicIdentity c x i t = some p) (hu : publicIdentity c x j u = some p) :
    t = u ∧ i = j := by
  obtain ⟨ot, hot, hpt⟩ := bind_some _ _ _ ht
  obtain ⟨pt, _, hpt'⟩ := map_some _ _ _ hpt
  obtain ⟨ou, hou, hpu⟩ := bind_some _ _ _ hu
  obtain ⟨pu, _, hpu'⟩ := map_some _ _ _ hpu
  have et : ot = p.mirror := congrArg PublicEvents.mirror hpt'
  have eu : ou = p.mirror := congrArg PublicEvents.mirror hpu'
  rw [et] at hot
  rw [eu] at hou
  exact final_mux_no_duplication c x i j t u p.mirror hot hou

end Casper.BiRealUnscr4x.Identity

