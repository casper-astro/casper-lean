import CasperLean.Blocks.HilbertFamily
import CasperLean.Blocks.HilbertFamilyFloat

/-! Unbounded clock histories for the represented Hilbert circuit. Each delay is
an explicitly initialized shift-register machine. There are no source enable,
reset, ready or validity ports. `none` is the model's unavailable-value marker,
not a physical valid bit or an assertion about vendor startup voltages. -/
namespace Casper.Blocks.HilbertFamily

abbrev History (α : Type) := Nat → Option α

/-- Cell k is the (k+1)st register. Only the requested finite prefix is observed. -/
def cells (x : History α) : Nat → Nat → Option α
  | 0, _ => none
  | t+1, 0 => x t
  | t+1, k+1 => cells x t k

def pipeline (depth : Nat) (x : History α) (t : Nat) : Option α :=
  match depth with
  | 0 => x t
  | k+1 => cells x t k

theorem pipeline_state_contract (x : History α) :
    (∀ k, cells x 0 k = none) ∧
    (∀ t, cells x (t+1) 0 = x t) ∧
    (∀ t k, cells x (t+1) (k+1) = cells x t k) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem cells_startup (x : History α) (t k : Nat) (h : t ≤ k) : cells x t k = none := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k => exact ih k (by omega)

theorem cells_delivery (x : History α) (t k : Nat) (h : k < t) :
    cells x t k = x (t-1-k) := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    cases k with
    | zero => simp [cells]
    | succ k =>
      rw [cells, ih k (by omega)]
      congr 1
      omega

theorem pipeline_startup (d : Nat) (x : History α) (t : Nat) (h : t < d) :
    pipeline d x t = none := by
  cases d with
  | zero => omega
  | succ k => exact cells_startup x t k (by omega)

theorem pipeline_delivery (d : Nat) (x : History α) (t : Nat) (h : d ≤ t) :
    pipeline d x t = x (t-d) := by
  cases d with
  | zero => simp [pipeline]
  | succ k =>
    have hc := cells_delivery x t k (by omega)
    simpa [pipeline, Nat.sub_sub, Nat.add_comm] using hc

theorem pipeline_formula (d : Nat) (x : History α) (t : Nat) :
    pipeline d x t = if d ≤ t then x (t-d) else none := by
  split
  · exact pipeline_delivery d x t (by assumption)
  · exact pipeline_startup d x t (by omega)

theorem pipeline_map (d : Nat) (x : History α) (f : α → β) (t : Nat) :
    pipeline d (fun s => (x s).map f) t = (pipeline d x t).map f := by
  rw [pipeline_formula, pipeline_formula]
  split <;> simp

theorem pipeline_cascade (a b : Nat) (x : History α) (t : Nat) :
    pipeline b (pipeline a x) t = pipeline (a+b) x t := by
  rw [pipeline_formula b (pipeline a x) t, pipeline_formula (a+b) x t]
  by_cases hb : b ≤ t
  · simp only [ite_eq_left hb]
    rw [pipeline_formula]
    by_cases ha : a ≤ t-b
    · have hab : a+b ≤ t := by omega
      simp only [ite_eq_left ha, ite_eq_left hab]
      congr 1
      omega
    · have hab : ¬ a+b ≤ t := by omega
      simp [ha, hab]
  · have hab : ¬ a+b ≤ t := by omega
    simp [hb, hab]

/-- An executable two-stage circuit: arithmetic registers, then conversion
registers. The public contract below uses one independent input-clock formula. -/
def staged (a b : Nat) (f : α → β) (g : β → γ) (x : History α) (t : Nat) : Option γ :=
  pipeline b (fun s => (pipeline a (fun u => (x u).map f) s).map g) t

theorem staged_contract (a b : Nat) (f : α → β) (g : β → γ) (x : History α) (t : Nat) :
    staged a b f g x t = (pipeline (a+b) x t).map (fun v => g (f v)) := by
  simp only [staged, pipeline_map, pipeline_cascade, Option.map_map, Function.comp_def]

theorem prefix_consistency (d t : Nat) (x y : History α)
    (h : ∀ s, s ≤ t → x s = y s) : pipeline d x t = pipeline d y t := by
  rw [pipeline_formula, pipeline_formula]
  split
  · exact h (t-d) (by omega)
  · rfl

def evalFixed (c : Config) (x : History (Frame Int c.lanes)) (t : Nat) :
    Option (Outputs Int c.lanes) :=
  if c.lanes = 0 then none else
    staged c.addLatency c.convLatency (arithmetic (halfRange (c.width-1)))
      (fun xs => reassemble (mapSlots (convertFixed (halfRange (c.width-1))) xs)) x t

theorem fixed_history_contract (c : Config) (x : History (Frame Int c.lanes))
    (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v) (t : Nat) :
    evalFixed c x t =
      if c.lanes = 0 then none else
      if c.addLatency + c.convLatency ≤ t then
        (x (t - (c.addLatency+c.convLatency))).map (fixedFormula (halfRange (c.width-1)))
      else none := by
  unfold evalFixed
  split
  · rfl
  · rw [staged_contract, pipeline_formula]
    split
    · rename_i ht
      cases hx : x (t-(c.addLatency+c.convLatency)) with
      | none => simp
      | some v =>
        simp only [Option.map_some]
        exact congrArg some (fixed_sample_contract _ v (legal _ v hx))
    · rfl

theorem fixed_empty (c : Config) (x : History (Frame Int c.lanes))
    (hn : c.lanes = 0) (t : Nat) : evalFixed c x t = none := by simp [evalFixed, hn]

theorem fixed_progress (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame Int c.lanes))
    (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v)
    (s : Nat) (v : Frame Int c.lanes) (hx : x s = some v) :
    evalFixed c x (s+c.addLatency+c.convLatency) =
      some (fixedFormula (halfRange (c.width-1)) v) := by
  rw [fixed_history_contract c x legal]
  simp only [ite_eq_right hn]
  have ht : c.addLatency+c.convLatency ≤ s+c.addLatency+c.convLatency := by omega
  have hs : s+c.addLatency+c.convLatency-(c.addLatency+c.convLatency) = s := by omega
  simp [ht, hs, hx]

def floatFormat (c : Config) : Float.Format := ⟨c.expWidth, c.precision⟩

def floatArithmetic (f : Float.Format) (x : Frame Float.Value n) : Slots Float.Value n :=
  let a := regroup x.a
  let b := regroup x.b
  ⟨fun i => Float.add f (a.real i) (b.real i),
   fun i => Float.sub f (b.real i) (a.real i),
   fun i => Float.sub f (a.imag i) (b.imag i),
   fun i => Float.add f (a.imag i) (b.imag i)⟩

def executeFloat (f : Float.Format) (x : Frame Float.Value n) : Outputs Float.Value n :=
  reassemble (floatArithmetic f x)

/-- Relational arithmetic clauses are independent of graph evaluation. -/
def FloatingContract (f : Float.Format) (x : Frame Float.Value n)
    (y : Outputs Float.Value n) : Prop := ∀ i,
  Float.AddSpec f (x.a i).re (x.b i).re (y.even i).re ∧
  Float.SubSpec f (x.a i).im (x.b i).im (y.even i).im ∧
  Float.AddSpec f (x.a i).im (x.b i).im (y.odd i).re ∧
  Float.SubSpec f (x.b i).re (x.a i).re (y.odd i).im

theorem float_sample_contract (f : Float.Format) (x : Frame Float.Value n) :
    FloatingContract f x (executeFloat f x) := by
  intro i
  exact ⟨Float.add_correct _ _ _, Float.sub_correct _ _ _,
    Float.add_correct _ _ _, Float.sub_correct _ _ _⟩

def evalFloat (c : Config) (x : History (Frame Float.Value c.lanes)) (t : Nat) :
    Option (Outputs Float.Value c.lanes) :=
  if c.lanes = 0 then none else staged c.addLatency 0
    (floatArithmetic (floatFormat c)) reassemble x t

theorem float_history_contract (c : Config) (x : History (Frame Float.Value c.lanes))
    (t : Nat) : evalFloat c x t =
      if c.lanes = 0 then none else
      if c.addLatency ≤ t then (x (t-c.addLatency)).map (executeFloat (floatFormat c)) else none := by
  simp only [evalFloat, staged_contract, Nat.add_zero, pipeline_formula]
  split
  · rfl
  · split <;> rfl

theorem float_history_numerical (c : Config) (x : History (Frame Float.Value c.lanes))
    (t : Nat) (v : Frame Float.Value c.lanes) (hn : c.lanes ≠ 0)
    (ht : c.addLatency ≤ t) (hx : x (t-c.addLatency) = some v) :
    ∃ y, evalFloat c x t = some y ∧ FloatingContract (floatFormat c) v y := by
  refine ⟨executeFloat (floatFormat c) v, ?_, float_sample_contract _ _⟩
  simp [float_history_contract, hn, ht, hx]

theorem float_progress (c : Config) (x : History (Frame Float.Value c.lanes))
    (s : Nat) (v : Frame Float.Value c.lanes) (hn : c.lanes ≠ 0)
    (hx : x s = some v) :
    evalFloat c x (s+c.addLatency) = some (executeFloat (floatFormat c) v) := by
  simp [float_history_contract, hn, hx]

/-- Ghost provenance is carried by registers; it does not depend on payload
inequality and is not an added physical Hilbert sideband. -/
structure Event (α : Type) where
  sourceClock : Nat
  payload : α
  deriving DecidableEq, Repr

def stamp (x : History α) (t : Nat) : Option (Event α) :=
  (x t).map (fun v => ⟨t, v⟩)

def mapEvent (f : α → β) (e : Event α) : Event β := ⟨e.sourceClock, f e.payload⟩

def evalFixedTagged (c : Config) (x : History (Frame Int c.lanes)) (t : Nat) :
    Option (Event (Outputs Int c.lanes)) :=
  if c.lanes = 0 then none else
    staged c.addLatency c.convLatency (mapEvent (arithmetic (halfRange (c.width-1))))
      (mapEvent (fun xs => reassemble (mapSlots (convertFixed (halfRange (c.width-1))) xs)))
      (stamp x) t

theorem tagged_fixed_projection (c : Config) (x : History (Frame Int c.lanes)) (t : Nat) :
    (evalFixedTagged c x t).map Event.payload = evalFixed c x t := by
  simp only [evalFixedTagged, evalFixed, staged_contract, pipeline_formula]
  split
  · rfl
  · split
    · simp [stamp, mapEvent, Option.map_map, Function.comp_def]
    · rfl

theorem tagged_fixed_contract (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame Int c.lanes))
    (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v)
    (t : Nat) (e : Event (Outputs Int c.lanes)) (he : evalFixedTagged c x t = some e) :
    t = e.sourceClock + c.addLatency + c.convLatency ∧
    ∃ v, x e.sourceClock = some v ∧ e.payload = fixedFormula (halfRange (c.width-1)) v := by
  simp only [evalFixedTagged, ite_eq_right hn, staged_contract, pipeline_formula] at he
  split at he
  · rename_i ht
    unfold stamp at he
    cases hx : x (t-(c.addLatency+c.convLatency)) with
    | none => simp [hx] at he
    | some v =>
      simp only [hx, Option.map_some, Option.some.injEq, mapEvent] at he
      cases he
      dsimp only
      refine ⟨by omega, v, hx, ?_⟩
      exact fixed_sample_contract _ v (legal _ v hx)
  · contradiction

theorem tagged_fixed_no_duplication (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame Int c.lanes))
    (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v)
    (t u : Nat) (e f : Event (Outputs Int c.lanes))
    (he : evalFixedTagged c x t = some e) (hf : evalFixedTagged c x u = some f)
    (hs : e.sourceClock = f.sourceClock) : t = u := by
  have h1 := (tagged_fixed_contract c hn x legal t e he).1
  have h2 := (tagged_fixed_contract c hn x legal u f hf).1
  omega

theorem event_identity (d t : Nat) (x : History α) (e : Event α)
    (h : pipeline d (stamp x) t = some e) :
    t = e.sourceClock + d ∧ x e.sourceClock = some e.payload := by
  rw [pipeline_formula] at h
  split at h
  · rename_i ht
    unfold stamp at h
    cases hx : x (t-d) with
    | none => simp [hx] at h
    | some v =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      cases h
      dsimp only
      exact ⟨by omega, hx⟩
  · contradiction

theorem event_no_duplication (d t u : Nat) (x : History α) (e f : Event α)
    (ht : pipeline d (stamp x) t = some e) (hu : pipeline d (stamp x) u = some f)
    (hs : e.sourceClock = f.sourceClock) : t = u := by
  have a := (event_identity d t x e ht).1
  have b := (event_identity d u x f hu).1
  omega

theorem event_order (d t u : Nat) (x : History α) (e f : Event α)
    (ht : pipeline d (stamp x) t = some e) (hu : pipeline d (stamp x) u = some f)
    (hs : e.sourceClock < f.sourceClock) : t < u := by
  have a := (event_identity d t x e ht).1
  have b := (event_identity d u x f hu).1
  omega

theorem event_delivery (d s : Nat) (x : History α) (v : α) (hx : x s = some v) :
    pipeline d (stamp x) (s+d) = some ⟨s, v⟩ := by
  rw [pipeline_delivery d (stamp x) (s+d) (by omega)]
  simp [stamp, hx]

theorem lane_identity (d t : Nat) (x : History (Fin n → α)) (e : Event (Fin n → α))
    (he : pipeline d (stamp x) t = some e) (i : Fin n) :
    ∃ v, x e.sourceClock = some v ∧ e.payload i = v i ∧ t = e.sourceClock+d := by
  have h := event_identity d t x e he
  exact ⟨e.payload, h.2, rfl, h.1⟩

def sideband (c : Config) (x : History α) (t : Nat) : Option α :=
  if c.lanes = 0 ∨ c.misc = false then none else pipeline (latency c) x t

theorem sideband_disabled (c : Config) (x : History α) (t : Nat) (hm : c.misc = false) :
    sideband c x t = none := by simp [sideband, hm]

theorem sideband_alignment (c : Config) (x : History α) (s : Nat) (v : α)
    (hn : c.lanes ≠ 0) (hm : c.misc = true) (hx : x s = some v) :
    sideband c (stamp x) (s+latency c) = some ⟨s, v⟩ := by
  simp only [sideband, hn, hm, Bool.true_eq_false, or_self, ite_false]
  exact event_delivery (latency c) s x v hx

theorem sideband_absence_independent (c : Config) (x : History α) (t : Nat) :
    sideband c x t = if c.lanes = 0 ∨ c.misc = false then none else
      if latency c ≤ t then x (t-latency c) else none := by
  simp [sideband, pipeline_formula]

theorem zero_latency_current (x : History α) (t : Nat) : pipeline 0 x t = x t := rfl

theorem one_cycle_boundary (x : History α) : pipeline 1 x 0 = none ∧ pipeline 1 x 1 = x 0 := by
  exact ⟨rfl, rfl⟩

theorem productive_every_clock (d : Nat) (v : α) (s : Nat) :
    pipeline d (fun _ => some v) (s+d) = some v := by
  exact pipeline_delivery d (fun _ => some v) (s+d) (by omega)

end Casper.Blocks.HilbertFamily
