import CasperLean.Core.Ports

/-!
Structured diagrams over the native CASPER port signatures. Emit one
`let s := drive block inputs marker` per scheduled node inside `finish fun x => …`.
An edge references its producer directly with `lane s i`. Only the local input
signature determines the size of the match, independent of scheduling depth.
Use `⟨k, by decide⟩` for checked, zero-based physical pin numbers.
-/
namespace Casper.Simulink.Diagram
open HW

variable {p q r s : Ports} {a b : Nat} {u v : Ty}

/-! ## Port adapters -/

abbrev pins (tys : List Ty) (hasSync : Bool := true) : Ports :=
  ⟨Fin tys.length, tys.get, hasSync⟩

def idBlock (p : Ports) : SimulinkBlock p p := ⟨id⟩

theorem idBlock_sync (hp : p.hasSync = true) : SyncContract (idBlock p) 0 :=
  ⟨hp, hp, fun _ => rfl⟩

/-- The full wire type must agree. The destination can drop sync, and a
source without sync drives a low marker even if its raw pulse is high. -/
def adapt (p q : Ports) (pick : q.Lane → p.Lane)
    (same : ∀ i, p.ty (pick i) = q.ty i) : SimulinkBlock p q :=
  wire pick same

theorem adapt_tv (pick : q.Lane → p.Lane) (same : ∀ i, p.ty (pick i) = q.ty i)
    (x : Stream p) (t : Nat) (i : q.Lane) :
    ((adapt p q pick same).run x t).tv i = (x t).tv (pick i) :=
  wire_tv pick same x t i

theorem adapt_sync (pick : q.Lane → p.Lane) (same : ∀ i, p.ty (pick i) = q.ty i)
    (hp : p.hasSync = true) (hq : q.hasSync = true) :
    SyncContract (adapt p q pick same) 0 :=
  wire_sync pick same hp hq

def ofSingle (ty : Ty) : SimulinkBlock (single ty) (pins [ty]) :=
  adapt _ _ (fun _ => ()) (Fin.cases rfl (fun i => Fin.elim0 i))

def toSingle (ty : Ty) : SimulinkBlock (pins [ty]) (single ty) :=
  adapt _ _ (fun _ => 0) (fun _ => rfl)

def pinProject (tys : List Ty) (i : Fin tys.length) (hasSync : Bool := true) :
    SimulinkBlock (pins tys hasSync) (single (tys.get i)) :=
  project (pins tys hasSync) i

/-- For example, `([1, 0, 1] : List (Fin 2)).get` and `by decide`. -/
def pinRewire (src dst : List Ty) (pick : Fin dst.length → Fin src.length)
    (same : ∀ i, src.get (pick i) = dst.get i) :
    SimulinkBlock (pins src) (pins dst) :=
  adapt _ _ pick same

/-- Reinterpretation preserves every bit, even across signedness or BP changes. -/
def reinterpretTy (u v : Ty) (h : u.w = v.w) : SimulinkBlock (single u) (single v) :=
  ⟨fun x t => ⟨fun _ => ((x t).data ()).cast h, (x t).sync⟩⟩

theorem reinterpretTy_bits (h : u.w = v.w) (x : Stream (single u)) (t : Nat) :
    (((reinterpretTy u v h).run x t).tv ()).bits = ((x t).tv ()).bits :=
  BitVec.toNat_cast h ((x t).data ())

theorem reinterpretTy_sync (u v : Ty) (h : u.w = v.w) :
    SyncContract (reinterpretTy u v h) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

def boolToPacked1 : SimulinkBlock (single flagTy) (single (packed 1)) :=
  reinterpretTy _ _ rfl

def packed1ToBool : SimulinkBlock (single (packed 1)) (single flagTy) :=
  reinterpretTy _ _ rfl

def zeroExt (w₁ w₂ : Nat) (_h : w₁ ≤ w₂) :
    SimulinkBlock (single (packed w₁)) (single (packed w₂)) :=
  ⟨fun x t => ⟨fun _ => ((x t).data ()).zeroExtend w₂, (x t).sync⟩⟩

theorem zeroExt_bits (h : a ≤ b) (x : Stream (single (packed a))) (t : Nat) :
    (((zeroExt a b h).run x t).tv ()).bits = ((x t).tv ()).bits :=
  BitVec.toNat_setWidth_of_le h

theorem zeroExt_sync (w₁ w₂ : Nat) (h : w₁ ≤ w₂) : SyncContract (zeroExt w₁ w₂ h) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-! ## Stream-level assembly -/

abbrev Inputs (p : Ports) := (i : p.Lane) → Stream (single (p.ty i))

/-- Build an ordered bundle without generating a dependent match at every
node. For a repeated native signature, emit a shared `Inputs` builder once. -/
def pinNil : Inputs (pins []) := fun i => Fin.elim0 i

def pinCons {ty : Ty} {tys : List Ty} (x : Stream (single ty)) (xs : Inputs (pins tys)) :
    Inputs (pins (ty :: tys))
  | ⟨0, _⟩ => x
  | ⟨i + 1, h⟩ => xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

def lane (x : Stream p) (i : p.Lane) : Stream (single (p.ty i)) :=
  (project p i).run x

theorem lane_tv (x : Stream p) (i : p.Lane) (t : Nat) :
    (lane x i t).tv () = (x t).tv i := rfl

def castLane (h : u = v) (x : Stream (single u)) : Stream (single v) := h ▸ x

theorem castLane_tv (h : u = v) (x : Stream (single u)) (t : Nat) :
    (castLane h x t).tv () = (x t).tv () := by
  subst v
  rfl

/-- Stream counterpart of `adapt`. In particular `tys.get i` for a literal
list of identical types need not reduce at a variable bus index `i`.
Prove the correspondence once and reuse the resulting input builder. -/
def reindex (p q : Ports) (pick : q.Lane → p.Lane)
    (same : ∀ i, p.ty (pick i) = q.ty i) (ins : Inputs p) : Inputs q :=
  fun i => castLane (same i) (ins (pick i))

theorem reindex_tv (pick : q.Lane → p.Lane) (same : ∀ i, p.ty (pick i) = q.ty i)
    (ins : Inputs p) (i : q.Lane) (t : Nat) :
    (reindex p q pick same ins i t).tv () = (ins (pick i) t).tv () :=
  castLane_tv (same i) _ t

def zeroFrame (p : Ports) : PortFrame p := ⟨fun _ => 0, false⟩

def constZero (ty : Ty) : Stream (single ty) := fun _ => zeroFrame _

/-- Take just the data from the indicated lanes. A separate marker expression
chooses the shared sync source, including for zero-data-port blocks. -/
def assemble (p : Ports) (ins : Inputs p) (sync : Nat → Bool) : Stream p :=
  fun t => ⟨fun i => (ins i t).data (), p.hasSync && sync t⟩

theorem assemble_tv (ins : Inputs p) (sync : Nat → Bool) (t : Nat) (i : p.Lane) :
    (assemble p ins sync t).tv i = (ins i t).tv () := rfl

theorem assemble_sync (hp : p.hasSync = true) (ins : Inputs p) (sync : Nat → Bool) :
    pulses (assemble p ins sync) = sync := by
  funext t
  simp [pulses, assemble, PortFrame.sync, hp]

def drive (blk : SimulinkBlock p q) (ins : Inputs p) (sync : Nat → Bool) : Stream q :=
  blk.run (assemble p ins sync)

theorem drive_spec {blk : SimulinkBlock p q} {F : Stream p → Stream q}
    (h : Spec blk F) (ins : Inputs p) (sync : Nat → Bool) :
    drive blk ins sync = F (assemble p ins sync) :=
  h _

theorem drive_sync {blk : SimulinkBlock p q} (h : SyncContract blk a)
    (ins : Inputs p) (sync : Nat → Bool) :
    pulses (drive blk ins sync) = shift a false sync := by
  rw [drive, h.2.2, assemble_sync h.1]

def finish (f : Stream p → Stream q) : SimulinkBlock p q := ⟨f⟩

theorem finish_sync {f : Stream p → Stream q} (hp : p.hasSync = true)
    (hq : q.hasSync = true) (h : ∀ x, pulses (f x) = shift a false (pulses x)) :
    SyncContract (finish f) a :=
  ⟨hp, hq, h⟩

/-! ## Small block-level compositions -/

/-- The caller selects the marker independently of the data branches.
Use the branch contracts to check alignment at that marker. -/
def pinGather (tys : List Ty)
    (branches : (i : Fin tys.length) → SimulinkBlock p (single (tys.get i)))
    (sync : Stream p → Nat → Bool) : SimulinkBlock p (pins tys) :=
  finish fun x => assemble (pins tys) (fun i => (branches i).run x) (sync x)

theorem pinGather_sync (tys : List Ty)
    (branches : (i : Fin tys.length) → SimulinkBlock p (single (tys.get i)))
    (sync : Stream p → Nat → Bool) (hp : p.hasSync = true)
    (hs : ∀ x, sync x = shift a false (pulses x)) :
    SyncContract (pinGather tys branches sync) a :=
  ⟨hp, rfl, fun x => (assemble_sync (p := pins tys) rfl _ _).trans (hs x)⟩

abbrev init (p : Ports) := idBlock p

/-- Retain the environment and its marker. Compute the shared stream once. -/
def appendOut (acc : SimulinkBlock p q) (next : SimulinkBlock q r) :
    SimulinkBlock p (join q r) :=
  finish fun x =>
    let y := acc.run x
    (parallel (idBlock q) next).run y

theorem appendOut_sync {acc : SimulinkBlock p q} (h : SyncContract acc a)
    (next : SimulinkBlock q r) : SyncContract (appendOut acc next) a :=
  ⟨h.1, h.2.1, h.2.2⟩

def step (acc : SimulinkBlock p q) (pick : r.Lane → q.Lane)
    (same : ∀ i, q.ty (pick i) = r.ty i) (blk : SimulinkBlock r s) :
    SimulinkBlock p (join q s) :=
  appendOut acc (series (adapt q r pick same) blk)

/-! ## Hierarchy -/

structure Subsystem (p q : Ports) where
  name : String
  block : SimulinkBlock p q
  shape : ShapeContract block := typed block

structure SyncSubsystem (p q : Ports) (latency : Nat) extends Subsystem p q where
  sync : SyncContract block latency

/-- The parent may reuse a child, feed it from several branches, or expose
only some outputs. Verify the parent using the child's specification alone. -/
theorem Subsystem.spec_comp (child : Subsystem p q) {F : Stream p → Stream q}
    (hc : Spec child.block F) (parent : SimulinkBlock p q → SimulinkBlock r s)
    {G : Stream r → Stream s} (hp : Spec (parent ⟨F⟩) G) :
    Spec (parent child.block) G := by
  have he : child.block = ⟨F⟩ := congrArg SimulinkBlock.mk (funext hc)
  rw [he]
  exact hp

/-- Supply the upstream block explicitly so elaboration need not reconstruct
it by unfolding a parent expressed with `drive` and local stream bindings. -/
theorem Subsystem.sync_comp (child : Subsystem q r) (before : SimulinkBlock p q)
    (hp : SyncContract before a) (hc : SyncContract child.block b) :
    SyncContract (series before child.block) (a + b) :=
  series_sync hp hc

/-! ## Registered feedback

At tick `t` both histories include sample `t`. The register input seen there
is the body's feedback output at `t-1`, or zero at reset. Masking the future
makes the construction total even for an opaque, potentially noncausal block.
For a causal body, `feedback_eq` removes the masks from the loop equation.
-/

variable {fb : Ports}

def through (x : Stream p) (t : Nat) : Stream p :=
  fun k => if k ≤ t then x k else zeroFrame p

def Causal (blk : SimulinkBlock p q) : Prop :=
  ∀ (x y : Stream p) (t : Nat), (∀ k, k ≤ t → x k = y k) → blk.run x t = blk.run y t

abbrev LoopStep (p q fb : Ports) :=
  Nat → Stream p → Stream fb → PortFrame q × PortFrame fb

/-- Extend the previous history once per tick. Looking up an old sample
does not recursively run the loop again. -/
private def history (body : LoopStep p q fb) (x : Stream p) : Nat → Stream fb
  | 0 => fun _ => zeroFrame fb
  | t + 1 =>
    let prev := history body x t
    let next := (body t (through x t) prev).2
    fun k => if k = t + 1 then next else prev k

def loopState (body : LoopStep p q fb) (x : Stream p) : Stream fb :=
  fun t => history body x t t

private theorem history_eq (body : LoopStep p q fb) (x : Stream p) (t : Nat) :
    history body x t = through (loopState body x) t := by
  funext k
  induction t with
  | zero =>
    cases k <;> simp [through, loopState, history]
  | succ t ih =>
    by_cases e : k = t + 1
    · subst k
      simp only [through, Nat.le_refl, ↓reduceIte, loopState]
    · have h : k ≤ t + 1 ↔ k ≤ t := by omega
      simp only [history, e, ↓reduceIte, ih, through, h]

/-- Full prefix semantics for a vector of registers and a separate output. -/
def causalLoop (body : LoopStep p q fb) : SimulinkBlock p q :=
  finish fun x t => (body t (through x t) (history body x t)).1

theorem causalLoop_step (body : LoopStep p q fb) (x : Stream p) (t : Nat) :
    ((causalLoop body).run x t, loopState body x (t + 1)) =
      body t (through x t) (through (loopState body x) t) := by
  rw [← history_eq]
  simp only [causalLoop, finish, loopState, history, ↓reduceIte]

private theorem through_eq {x y : Stream p} {t : Nat} (h : ∀ k, k ≤ t → x k = y k) :
    through x t = through y t := by
  funext k
  unfold through
  split
  · exact h k ‹_›
  · rfl

theorem causalLoop_causal (body : LoopStep p q fb) : Causal (causalLoop body) := by
  intro x y t h
  have hh : history body x t = history body y t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have h' : ∀ k, k ≤ t → x k = y k := fun k hk => h k (Nat.le.step hk)
      rw [history, history, ih h', through_eq h']
  simp only [causalLoop, finish, hh, through_eq h]

/-- Frame-local specialization. The last argument holds the previous result
of the step's second projection, with every register initially zero. -/
def feedback1 (next : Nat → PortFrame p → PortFrame fb → PortFrame q × PortFrame fb) :
    SimulinkBlock p q :=
  causalLoop (fb := fb) fun t x reg => next t (x t) (reg t)

def joinStreams (x : Stream p) (reg : Stream fb) : Stream (join p fb) :=
  fun t => ⟨sumCase (x t).data (reg t).data, (x t).pulse⟩

/-- As in `parallel`, only the left side owns the shared marker. -/
def splitFrame (y : PortFrame (join q fb)) : PortFrame q × PortFrame fb :=
  (⟨fun i => y.data (.inl i), y.pulse⟩, ⟨fun i => y.data (.inr i), y.sync⟩)

variable (blk : SimulinkBlock (join p fb) (join q fb))

def loopBody : LoopStep p q fb :=
  fun t x reg => splitFrame (blk.run (joinStreams x reg) t)

def feedbackState : Stream p → Stream fb := loopState (loopBody blk)

def feedback : SimulinkBlock p q := causalLoop (loopBody blk)

theorem feedback_shape : ShapeContract (feedback blk) := typed _

theorem feedback_causal : Causal (feedback blk) := causalLoop_causal _

theorem feedback_zero (x : Stream p) : feedbackState blk x 0 = zeroFrame fb := rfl

theorem feedback_run (x : Stream p) (t : Nat) :
    (feedback blk).run x t =
      (loopBody blk t (through x t) (through (feedbackState blk x) t)).1 := by
  have he := congrArg Prod.fst (causalLoop_step (loopBody blk) x t)
  exact he

theorem feedback_succ (x : Stream p) (t : Nat) :
    feedbackState blk x (t + 1) =
      (loopBody blk t (through x t) (through (feedbackState blk x) t)).2 :=
  congrArg Prod.snd (causalLoop_step (loopBody blk) x t)

theorem feedback_eq (hc : Causal blk) (x : Stream p) (t : Nat) :
    ((feedback blk).run x t, feedbackState blk x (t + 1)) =
      splitFrame (blk.run (joinStreams x (feedbackState blk x)) t) := by
  rw [feedback_run, feedback_succ]
  unfold loopBody
  apply congrArg splitFrame
  apply hc
  intro k hk
  simp only [joinStreams, through, hk, ↓reduceIte]

theorem feedback_sync (h : SyncContract blk a) : SyncContract (feedback blk) a := by
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  funext t
  rw [pulses, feedback_run]
  change pulses (blk.run (joinStreams (through x t) (through (feedbackState blk x) t))) t = _
  rw [h.2.2]
  change shift a false (pulses (through x t)) t = _
  simp only [shift, pulses, through, Nat.sub_le, ↓reduceIte]

end Casper.Simulink.Diagram
