import CasperLean.Blocks.TapConfig
import CasperLean.Blocks.TapMemory

/-!
# Exact resolved counter widths and full physical RAM depth for PFB tap

For active D, the two-result log2 exponent minus the power-of-two correction
is clamped below by two, giving `max(log2(D-1)+1, 2)`. The sync counter's expression
`max(ceil(log2(D+1)), 2)` is `max(log2(D)+1, 2)`. Floating-point MATLAB evaluation
of these expressions is an external correspondence boundary; these definitions
are the exact resolved integer geometry.

The data proof's reduced ring has only the `R = D-B` reachable addresses. This
module supplies an independently executed RAM with every address in the full
power-of-two depth and proves that zero extension commutes with every write.
Thus the larger source RAM has the same readout, while every unreachable cell
retains its initial zero payload for every finite input history.
-/

namespace CasperLean.Tap.Geometry

universe u

def ramWidth (delay : Nat) : Nat := max (Nat.log2 (delay - 1) + 1) 2
def syncWidth (delay : Nat) : Nat := max (Nat.log2 delay + 1) 2
def ramDepth (delay : Nat) : Nat := 2 ^ ramWidth delay

theorem resolved_widths (d : Nat) :
    ramWidth d = max (Nat.log2 (d-1)+1) 2 ∧
    ramDepth d = 2 ^ max (Nat.log2 (d-1)+1) 2 ∧
    syncWidth d = max (Nat.log2 d + 1) 2 := ⟨rfl,rfl,rfl⟩

theorem ram_width_boundaries :
    ramWidth 3 = 2 ∧ ramWidth 4 = 2 ∧ ramWidth 5 = 3 ∧
    ramWidth 4503599627370497 = 53 ∧ ramWidth 9007199254740992 = 53 := by decide

theorem ram_width_ge_two (delay : Nat) : 2 ≤ ramWidth delay := Nat.le_max_right _ _
theorem sync_width_ge_two (delay : Nat) : 2 ≤ syncWidth delay := Nat.le_max_right _ _

theorem delay_fits_ram_depth (delay : Nat) : delay ≤ ramDepth delay := by
  have h : delay - 1 < 2 ^ (Nat.log2 (delay - 1) + 1) := Nat.lt_log2_self
  have hp : 2 ^ (Nat.log2 (delay - 1) + 1) ≤ 2 ^ ramWidth delay :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_left _ _)
  unfold ramDepth
  omega

theorem delay_fits_sync_word (delay : Nat) : delay < 2 ^ syncWidth delay := by
  have h : delay < 2 ^ (Nat.log2 delay + 1) := Nat.lt_log2_self
  exact Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_left _ _))

/-- Both source counter widths can hold every reachable counter state exactly. -/
theorem ram_counter_word_exact (delay address : Nat) (ha : address < delay) :
    (BitVec.ofNat (ramWidth delay) address).toNat = address := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (delay_fits_ram_depth delay))

theorem sync_counter_word_exact (delay counter : Nat) (hc : counter ≤ delay) :
    (BitVec.ofNat (syncWidth delay) counter).toNat = counter := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (delay_fits_sync_word delay))

theorem source_config_geometry (c : Config) :
    c.capacity ≤ ramDepth c.delay ∧
    c.capacity - 1 < ramDepth c.delay ∧ c.delay < 2 ^ syncWidth c.delay := by
  have hn : 0 < ramDepth c.delay := Nat.pow_pos (by decide)
  have hd := delay_fits_ram_depth c.delay
  have hle : c.capacity ≤ c.delay := Nat.sub_le _ _
  exact ⟨Nat.le_trans hle hd, by omega, delay_fits_sync_word _⟩

/-- The smaller ring's address is embedded without truncation in the drawn RAM. -/
def liftIndex (h : R ≤ depth) (i : Fin R) : Fin depth :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

def extendCells (cells : Fin R → Option α) (i : Fin depth) : Option α :=
  if hi : i.val < R then cells ⟨i.val, hi⟩ else none

theorem extend_on_ring (h : R ≤ depth) (cells : Fin R → Option α) (i : Fin R) :
    extendCells cells (liftIndex h i) = cells i := by
  simp [extendCells, liftIndex, i.isLt]

theorem extend_outside_ring (cells : Fin R → Option α) (i : Fin depth)
    (hi : R ≤ i.val) : extendCells cells i = none := by
  simp [extendCells, show ¬i.val < R by omega]

theorem extend_write (h : R ≤ depth) (cells : Fin R → Option α)
    (address : Fin R) (x : α) :
    extendCells (fun j => if j = address then some x else cells j) =
      (fun i : Fin depth =>
        if i = liftIndex h address then some x else extendCells cells i) := by
  funext i
  by_cases hi : i.val < R
  · have he : (⟨i.val,hi⟩ : Fin R) = address ↔ i = liftIndex h address := by
      constructor
      · intro he
        exact Fin.ext (congrArg (fun x : Fin R => x.val) he)
      · intro he
        exact Fin.ext (congrArg (fun x : Fin depth => x.val) he)
    simp only [extendCells, hi, ↓reduceDIte, he]
  · have hne : i ≠ liftIndex h address := by
      intro he
      have hv := congrArg Fin.val he
      have := address.isLt
      simp only [liftIndex] at hv
      omega
    simp [extendCells, hi, hne]

/-- Full power-of-two memory state, including all addresses the source counter never visits. -/
structure PhysicalRing (depth : Nat) (α : Type u) where
  address : Fin depth
  cells : Fin depth → Option (Memory.Event α)

theorem PhysicalRing.ext (s t : PhysicalRing depth α)
    (ha : s.address = t.address) (hc : s.cells = t.cells) : s = t := by
  cases s
  cases t
  cases ha
  cases hc
  rfl

def embedRing (p : Memory.Params) (h : p.capacity ≤ depth)
    (s : Memory.RingState p α) : PhysicalRing depth α :=
  ⟨liftIndex h s.address, extendCells s.cells⟩

def physicalInitial (p : Memory.Params) (h : p.capacity ≤ depth) : PhysicalRing depth α :=
  ⟨⟨0, Nat.lt_of_lt_of_le (Memory.capacity_positive p) h⟩, fun _ => none⟩

/-- Source count-limited update, at the full physical address width. -/
def physicalAdvance (p : Memory.Params) (h : p.capacity ≤ depth)
    (address : Fin depth) : Fin depth :=
  if hn : address.val + 1 < p.capacity then
    ⟨address.val + 1, Nat.lt_of_lt_of_le hn h⟩
  else ⟨0, Nat.lt_of_lt_of_le (Memory.capacity_positive p) h⟩

def physicalStep (p : Memory.Params) (h : p.capacity ≤ depth)
    (s : PhysicalRing depth α) (event : Nat) (x : α) : PhysicalRing depth α :=
  ⟨physicalAdvance p h s.address,
    fun i => if i = s.address then some (event,x) else s.cells i⟩

theorem advance_embedding (p : Memory.Params) (h : p.capacity ≤ depth) (a : Fin p.capacity) :
    physicalAdvance p h (liftIndex h a) = liftIndex h (Memory.advance p a) := by
  apply Fin.ext
  rw [show (liftIndex h (Memory.advance p a)).val = (Memory.advance p a).val by rfl,
    Memory.advance_value]
  unfold physicalAdvance liftIndex
  split <;> simp_all

theorem initial_embedding (p : Memory.Params) (h : p.capacity ≤ depth) :
    embedRing p h (Memory.ringInitial p : Memory.RingState p α) = physicalInitial p h := by
  apply PhysicalRing.ext
  · rfl
  · funext i
    simp [embedRing, Memory.ringInitial, physicalInitial, extendCells]

/-- Every physical write, including wraparound, is exactly the embedded reduced write. -/
theorem step_embedding (p : Memory.Params) (h : p.capacity ≤ depth)
    (s : Memory.RingState p α) (event : Nat) (x : α) :
    embedRing p h (Memory.ringStep p s event x) =
      physicalStep p h (embedRing p h s) event x := by
  apply PhysicalRing.ext
  · exact (advance_embedding p h s.address).symm
  · exact extend_write h s.cells s.address (event,x)

def physicalStates (p : Memory.Params) (h : p.capacity ≤ depth) (input : Nat → α) :
    Nat → PhysicalRing depth α
  | 0 => physicalInitial p h
  | t + 1 => physicalStep p h (physicalStates p h input t) t (input t)

theorem physical_states_embedding (p : Memory.Params) (h : p.capacity ≤ depth)
    (input : Nat → α) (t : Nat) :
    physicalStates p h input t = embedRing p h (Memory.ringStates p input t) := by
  induction t with
  | zero => exact (initial_embedding p h).symm
  | succ t ih =>
    rw [physicalStates, ih, ← step_embedding, Memory.ringStates]

/-- Every unused cell remains zero forever; no assumption about input values occurs. -/
theorem unused_cells_zero (p : Memory.Params) (h : p.capacity ≤ depth)
    (input : Nat → α) (t : Nat) (i : Fin depth) (hi : p.capacity ≤ i.val) :
    (physicalStates p h input t).cells i = none := by
  rw [physical_states_embedding]
  exact extend_outside_ring _ i hi

theorem physical_read_embedding (p : Memory.Params) (h : p.capacity ≤ depth)
    (s : Memory.RingState p α) :
    (embedRing p h s).cells (embedRing p h s).address = s.cells s.address :=
  extend_on_ring h s.cells s.address

theorem physical_read_contract (p : Memory.Params) (h : p.capacity ≤ depth)
    (input : Nat → α) (t : Nat) :
    (physicalStates p h input t).cells (physicalStates p h input t).address =
      if p.capacity ≤ t then some (t-p.capacity,input (t-p.capacity)) else none := by
  rw [physical_states_embedding, physical_read_embedding]
  exact Memory.preedgeRead_contract p input t

/-- Full physical RAM together with its B readout registers. -/
structure FullState (p : Memory.Params) (depth : Nat) (α : Type u) where
  ram : PhysicalRing depth α
  readout : LastTapReal.Pipeline.Registers p.bramLatency (Option (Memory.Event α))

theorem FullState.ext (s t : FullState p depth α)
    (hr : s.ram = t.ram) (hp : s.readout = t.readout) : s = t := by
  cases s
  cases t
  cases hr
  cases hp
  rfl

def embedState (p : Memory.Params) (h : p.capacity ≤ depth)
    (s : Memory.State p α) : FullState p depth α := ⟨embedRing p h s.ram, s.readout⟩

def fullInitial (p : Memory.Params) (h : p.capacity ≤ depth) : FullState p depth α :=
  ⟨physicalInitial p h, LastTapReal.Pipeline.initial⟩

def fullStep (p : Memory.Params) (h : p.capacity ≤ depth)
    (s : FullState p depth α) (event : Nat) (x : α) : FullState p depth α :=
  ⟨physicalStep p h s.ram event x,
    LastTapReal.Pipeline.shift s.readout (s.ram.cells s.ram.address)⟩

theorem full_initial_embedding (p : Memory.Params) (h : p.capacity ≤ depth) :
    embedState p h (Memory.initial p : Memory.State p α) = fullInitial p h := by
  apply FullState.ext
  · exact initial_embedding p h
  · rfl

theorem full_step_embedding (p : Memory.Params) (h : p.capacity ≤ depth)
    (s : Memory.State p α) (event : Nat) (x : α) :
    embedState p h (Memory.transition p s event x) =
      fullStep p h (embedState p h s) event x := by
  apply FullState.ext
  · exact step_embedding p h s.ram event x
  · change LastTapReal.Pipeline.shift s.readout (s.ram.cells s.ram.address) =
      LastTapReal.Pipeline.shift s.readout
        ((embedRing p h s.ram).cells (embedRing p h s.ram).address)
    rw [physical_read_embedding]

def fullStates (p : Memory.Params) (h : p.capacity ≤ depth) (input : Nat → α) :
    Nat → FullState p depth α
  | 0 => fullInitial p h
  | t + 1 => fullStep p h (fullStates p h input t) t (input t)

theorem full_states_embedding (p : Memory.Params) (h : p.capacity ≤ depth)
    (input : Nat → α) (t : Nat) :
    fullStates p h input t = embedState p h (Memory.states p input t) := by
  induction t with
  | zero => exact (full_initial_embedding p h).symm
  | succ t ih => rw [fullStates, ih, ← full_step_embedding, Memory.states_succ]

def fullObserve (s : FullState p depth α) : Option (Memory.Event α) :=
  (LastTapReal.Pipeline.read s.readout (s.ram.cells s.ram.address)).join

theorem full_observe_embedding (p : Memory.Params) (h : p.capacity ≤ depth)
    (s : Memory.State p α) : fullObserve (embedState p h s) = Memory.observe p s := by
  unfold fullObserve embedState Memory.observe
  rw [physical_read_embedding]

/-- The full-depth independently executed RAM has the reduced model's exact clock contract. -/
theorem full_run_contract (p : Memory.Params) (h : p.capacity ≤ depth)
    (input : Nat → α) (t : Nat) :
    fullObserve (fullStates p h input t) =
      if Memory.delay p ≤ t then some (t-Memory.delay p,input (t-Memory.delay p)) else none := by
  rw [full_states_embedding, full_observe_embedding]
  exact Memory.run_contract p input t

theorem source_depth_fits (p : Memory.Params) : p.capacity ≤ ramDepth (Memory.delay p) :=
  Nat.le_trans (Nat.le_add_right _ _) (delay_fits_ram_depth _)

/-- Instantiate the physical memory theorem with the exact source power-of-two depth. -/
theorem source_ram_contract (p : Memory.Params) (input : Nat → α) (t : Nat) :
    fullObserve (fullStates p (source_depth_fits p) input t) =
      if Memory.delay p ≤ t then some (t-Memory.delay p,input (t-Memory.delay p)) else none :=
  full_run_contract p (source_depth_fits p) input t

theorem source_address_word_exact (p : Memory.Params) (input : Nat → α) (t : Nat) :
    (BitVec.ofNat (ramWidth (Memory.delay p)) (Memory.ringStates p input t).address.val).toNat =
      (Memory.ringStates p input t).address.val := by
  apply ram_counter_word_exact
  have h := (Memory.ringStates p input t).address.isLt
  unfold Memory.delay
  omega

theorem source_unused_cells_zero (p : Memory.Params) (input : Nat → α) (t : Nat)
    (i : Fin (ramDepth (Memory.delay p))) (hi : p.capacity ≤ i.val) :
    (fullStates p (source_depth_fits p) input t).ram.cells i = none := by
  rw [full_states_embedding]
  exact extend_outside_ring _ i hi

end CasperLean.Tap.Geometry
