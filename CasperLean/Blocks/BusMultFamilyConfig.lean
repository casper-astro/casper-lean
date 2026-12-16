import CasperLean.Blocks.BusMultFamilyArithmetic

/-! Source-shaped resolved integer-array frontend and MATLAB mask/cache/reuse
lifecycle model for `casper_library_bus/bus_mult` at
`xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`.

Arrays retain both dimensions and MATLAB column-major order before vector
normalization (`isvector` + `reshape(..., 1, [])`). Source errors, typed
primitive boundaries, and empty placeholder construction remain distinct from
successful executable circuits. The `Mask` namespace models raw 11-class MATLAB
values, UTF-16 surrogate pairs, `±∞` / imaginary-NaN / empty shapes, standalone
vs cell-element `strcmp`, `get_var`, `same_state` v3, `same_state_exact`,
separate-key `save_state`, `invalidate_state` / `begin_bus_redraw`, `reuse_block`
with preserved omitted child parameters, and short-circuit child errors. -/
namespace Casper.BusMultFamily

structure Matrix where
  rows : Nat
  cols : Nat
  cells : List Int
  deriving DecidableEq, Repr

namespace Matrix
def row (xs : List Int) : Matrix := ⟨1, xs.length, xs⟩
def column (xs : List Int) : Matrix := ⟨xs.length, 1, xs⟩
def scalar (x : Int) : Matrix := row [x]
def valid (m : Matrix) : Bool := m.cells.length == m.rows * m.cols
def isVector (m : Matrix) : Bool := m.rows == 1 || m.cols == 1
def toRow (m : Matrix) : Matrix := row m.cells
def length (m : Matrix) : Nat := if m.cells.isEmpty then 0 else max m.rows m.cols
def entry (m : Matrix) (r c : Nat) : Int := m.cells.getD (c * m.rows + r) 0
def linear (m : Matrix) (i : Nat) : Int := m.cells.getD i 0
def repeatHoriz (m : Matrix) (n : Nat) : Matrix :=
  ⟨m.rows, m.cols * n, (List.replicate n m.cells).flatten⟩
def twiceVertical (m : Matrix) : Matrix :=
  ⟨2 * m.rows, m.cols, (List.range m.cols).flatMap fun c =>
    let xs := (m.cells.drop (c * m.rows)).take m.rows
    xs ++ xs⟩
def scale (n : Int) (m : Matrix) : Matrix :=
  {m with cells := m.cells.map (n * ·)}
end Matrix

structure Params where
  nBitsA : Matrix
  binPtA : Matrix
  typeA : Matrix
  cmplxA : Bool
  nBitsB : Matrix
  binPtB : Matrix
  typeB : Matrix
  cmplxB : Bool
  nBitsOut : Matrix
  binPtOut : Matrix
  typeOut : Matrix
  overflow : Matrix
  quantization : Matrix
  floatingPoint : Bool
  floatType : Int
  expWidth : Int
  fracWidth : Int
  inputVecA : Int
  inputVecB : Int
  pipelineCmultEn : Bool
  pipelineLatency : Int
  misc : Bool
  multLatency : Int
  addLatency : Int
  convLatency : Int
  maxFanout : Int
  fanLatency : Int
  multiplierImplementation : String
  deriving DecidableEq, Repr

def fallbackDefaults : Params :=
  { nBitsA := .scalar 0, binPtA := .scalar 4, typeA := .scalar 1, cmplxA := false,
    nBitsB := .scalar 4, binPtB := .scalar 3, typeB := .scalar 1, cmplxB := true,
    nBitsOut := .scalar 12, binPtOut := .scalar 7, typeOut := .scalar 1,
    overflow := .scalar 0, quantization := .scalar 0,
    floatingPoint := false, floatType := 1, expWidth := 8, fracWidth := 24,
    inputVecA := 1, inputVecB := 1, pipelineCmultEn := false, pipelineLatency := 2,
    misc := true, multLatency := 3, addLatency := 1, convLatency := 1,
    maxFanout := 2, fanLatency := 0, multiplierImplementation := "behavioral HDL" }

def maskDefaults : Params :=
  { fallbackDefaults with
    cmplxA := true, expWidth := 6, fracWidth := 19, pipelineLatency := 0 }

def Params.both (p : Params) : Bool := p.cmplxA && p.cmplxB
def Params.mixed (p : Params) : Bool := p.cmplxA != p.cmplxB
def Params.embedded (p : Params) : Bool :=
  p.multiplierImplementation == "embedded multiplier core"
def Params.floatFormat (p : Params) : Casper.CmultFamily.FloatFormat :=
  if p.floatType = 2 then ⟨p.expWidth.toNat, p.fracWidth.toNat⟩ else ⟨8, 24⟩
def Params.dupLatency (p : Params) : Int :=
  if p.both then p.fanLatency - 1 else p.fanLatency
def Params.replicationLatency (p : Params) : Nat := p.dupLatency.toNat
def Params.inputLatency (p : Params) : Nat :=
  if p.both && decide (0 ≤ p.dupLatency) then 1 else 0
/-- Interstage pipeline between complex multipliers and adders is inserted for
both fixed and floating CC when `embedded && pipelineCmultEn`. -/
def Params.extraLatency (p : Params) : Nat :=
  if p.both && p.pipelineCmultEn && p.embedded
  then p.pipelineLatency.toNat else 0
def Params.miscLatency (p : Params) : Int :=
  (p.replicationLatency : Int) + p.multLatency +
    (if p.both then
      (p.inputLatency : Int) + p.addLatency + (p.extraLatency : Int) +
        (if p.floatingPoint then 0 else p.convLatency)
     else 0)

/-- Exact fanout latency split: for every nonnegative `fanLatency`,
`replicationLatency + inputLatency = fanLatency` (CASPER-384 fixed). -/
theorem fan_latency_sum_exact (p : Params) (hf : 0 ≤ p.fanLatency) :
    p.replicationLatency + p.inputLatency = p.fanLatency.toNat := by
  simp only [Params.replicationLatency, Params.inputLatency, Params.dupLatency]
  by_cases h : p.both = true
  · by_cases h0 : 1 ≤ p.fanLatency
    · simp only [h, ite_true, show 0 ≤ p.fanLatency - 1 by omega, decide_true, Bool.and_true]
      omega
    · simp only [h, ite_true, show ¬ (0 ≤ p.fanLatency - 1) by omega, decide_false, Bool.and_false,
        Bool.false_eq_true, ite_false]
      omega
  · have hf' : p.both = false := by cases hb : p.both <;> simp_all
    simp [hf']

inductive Issue where
  | malformedResolvedArray
  | negativeFanLatency
  | maxFanout
  | invalidFloatWidth (name : String)
  | nonPositiveFloatingVector
  | zeroWidthLane
  | nonVectorDescriptor
  | invalidSelector (field : String) (index : Nat)
  | conflictingComponents (bus : String)
  | nonintegralReplication (parameter : String)
  | reshapeSize (parameter : String)
  | emptyFanoutDenominator
  | expandLengths (bus : String)
  | expandWidth (bus : String) (index : Nat)
  | totalWidth (bus : String) (index : Nat)
  | expandPoint (bus : String) (index : Nat)
  | expandType (bus : String) (index : Nat)
  | booleanFormat (bus : String) (index : Nat)
  | missingInputPort (bus : String) (port : Nat)
  | outputIndex (index : Nat)
  | outputType (index : Nat)
  | complexInputPoint (bus : String) (index : Nat)
  | complexOutputPoint (index : Nat)
  | primitiveBoundary (reason : String)
  deriving DecidableEq, Repr

instance initResultDecidableEq [DecidableEq α] : DecidableEq (Except Issue α)
  | .ok a, .ok b => if h : a = b then .isTrue (by cases h; rfl)
      else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (by cases h; rfl)
      else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (by intro e; cases e)
  | .error _, .ok _ => .isFalse (by intro e; cases e)

def optionResult (value : Option α) (failure : ε) : Except ε α :=
  match value with
  | none => .error failure
  | some x => .ok x

/-- Exact MATLAB `bus_mult_init.m:102-103` placeholder condition (CASPER-249):
fixed mode with empty or all-zero `n_bits_a` or `n_bits_b`, independent of shape. -/
def isPlaceholder (p : Params) : Bool :=
  !p.floatingPoint && (p.nBitsA.cells.isEmpty || p.nBitsB.cells.isEmpty ||
    p.nBitsA.cells.all (· == 0) || p.nBitsB.cells.all (· == 0))

/-- Exact MATLAB `fp_cmult_labels` (`bus_mult_init.m:634-644`): cycles valid
codes in `0..2` across `count` lanes and replaces invalid codes with `0`. -/
def fpCmultLabels (saved : Matrix) (count : Nat) : Matrix :=
  if saved.isVector && !saved.cells.isEmpty then
    let n := saved.cells.length
    Matrix.row ((List.range count).map fun i =>
      let v := saved.cells.getD (i % n) 0
      if v == 0 || v == 1 || v == 2 then v else 0)
  else
    Matrix.row (List.replicate count 0)

def checkSelector (m : Matrix) (field : String) (codes : List Int) : Except Issue Unit :=
  match m.cells.findIdx? (fun v => !codes.contains v) with
  | none => .ok ()
  | some idx => .error (.invalidSelector field idx)

def checkPositiveWidths (m : Matrix) (bus : String) : Except Issue Unit :=
  match m.cells.findIdx? (fun w => decide (w ≤ 0)) with
  | none => .ok ()
  | some idx => .error (.expandWidth bus idx)

def componentCount (sizes : List Nat) (bus : String) : Except Issue Nat :=
  let unique := sizes.eraseDups
  if 2 < unique.length ∨ (unique.length = 2 ∧ (¬unique.contains 1 ∨ unique.contains 0)) then
    .error (.conflictingComponents bus)
  else .ok (sizes.foldl max 0)

def replicateTo (m : Matrix) (divisor target : Nat) (name : String) : Except Issue Matrix :=
  if divisor = 0 ∨ target % divisor != 0 then .error (.nonintegralReplication name)
  else .ok (m.repeatHoriz (target / divisor))

def doubleAsRow (m : Matrix) (target : Nat) (name : String) : Except Issue Matrix :=
  let d := m.twiceVertical
  if d.cells.length = target then .ok (.row d.cells) else .error (.reshapeSize name)

structure Triplet where
  widths : Matrix
  points : Matrix
  types : Matrix
  deriving DecidableEq, Repr

def Triplet.repeatHoriz (a : Triplet) (n : Nat) : Triplet :=
  ⟨a.widths.repeatHoriz n, a.points.repeatHoriz n, a.types.repeatHoriz n⟩

def completeTriplet (a : Triplet) (lengths : Nat × Nat × Nat) (count : Nat)
    (name : String) : Except Issue Triplet := do
  let w ← replicateTo a.widths lengths.1 count (name ++ ".width")
  let b ← replicateTo a.points lengths.2.1 count (name ++ ".point")
  let t ← replicateTo a.types lengths.2.2 count (name ++ ".type")
  pure ⟨w, b, t⟩

def doubleTriplet (a : Triplet) (count : Nat) (name : String) : Except Issue Triplet := do
  let w ← doubleAsRow a.widths count (name ++ ".width")
  let b ← doubleAsRow a.points count (name ++ ".point")
  let t ← doubleAsRow a.types count (name ++ ".type")
  pure ⟨w, b, t⟩

def checkBooleanFormat (t : Triplet) (bus : String) : Except Issue Unit :=
  let n := t.widths.cells.length
  match (List.range n).find? (fun i =>
      t.types.linear i == 2 && (t.widths.linear i != 1 || t.points.linear i != 0)) with
  | none => .ok ()
  | some i => .error (.booleanFormat bus i)

structure Field where
  offset : Nat
  width : Nat
  point : Int
  arith : Int
  deriving DecidableEq, Repr

/-- IEEE-754 double `flintmax = 2^53`, matching `bus_expand_init.m:92-104`. -/
def flintmax : Nat := 2 ^ 53

/-- Single-pass `bus_expand_init.m` validator: width, running `uint64` offset
against `flintmax = 2^53`, binary point, arithmetic type, and Boolean format. -/
def expandFieldList (a : Triplet) (bus : String) :
    List Nat → Nat → Except Issue (List Field)
  | [], _ => .ok []
  | i :: indices, offset =>
    let w := a.widths.linear i
    let b := a.points.linear (if a.points.length = 1 then 0 else i)
    let t := a.types.linear (if a.types.length = 1 then 0 else i)
    if w ≤ 0 then .error (.expandWidth bus i)
    else if offset + w.toNat > flintmax then .error (.totalWidth bus i)
    else if w < b then .error (.expandPoint bus i)
    else if t != 0 && t != 1 && t != 2 && t != 9 then .error (.expandType bus i)
    else if t == 2 && (w != 1 || b != 0) then .error (.booleanFormat bus i)
    else match expandFieldList a bus indices (offset + w.toNat) with
      | .error e => .error e
      | .ok rest => .ok (if t != 9 then ⟨offset, w.toNat, b, t⟩ :: rest else rest)

/-- Executable `bus_expand` child. Boolean type 2 retains its actual format. -/
def expandFields (a : Triplet) (bus : String) : Except Issue (List Field) :=
  let n := a.widths.length
  if (a.points.length != n && a.points.length != 1) ||
      (a.types.length != n && a.types.length != 1) then .error (.expandLengths bus)
  else expandFieldList a bus (List.range n) 0

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

def updateCount (reads : List Nat) (idx : Nat) : List Nat :=
  reads.mapIdx fun i c => if i == idx then c + 1 else c

/-- Assign replicated source ports sequentially while tracking per-gain read
counts, matching `bus_mult_init.m:682-690`. -/
def assignPairReplicas (lanes fanout : Nat) : List Nat → List Nat → List Nat × List Nat
  | [], reads => ([], reads)
  | g :: gs, reads =>
      let r := reads.getD g 0
      let replica := r / fanout
      let port := g + replica * lanes
      let reads' := updateCount reads g
      let (rest, finalReads) := assignPairReplicas lanes fanout gs reads'
      (port :: rest, finalReads)

/-- Exact zero-based port routing (`bus_mult_init.m:673-698`, CASPER-089 fixed):
for the real operand opposite a complex operand (`pairGains = true`), each
complex output pair `(2*p, 2*p+1)` shares one logical gain `g_p` and allocates
replicas as reads exceed `fanout`. Otherwise cyclic routing is used. -/
def laneSources (lanes outputs fanout : Nat) (complexOperand pairGains : Bool) :
    Nat × List Nat :=
  if pairGains then
    let legacyCopies := ceilDiv outputs (lanes * fanout)
    let readsPerGain := max 2 (ceilDiv outputs (lanes * legacyCopies))
    let pairCount := outputs / 2
    let pairGainsList :=
      (List.range pairCount).map fun p => ((2 * p + 1) / readsPerGain) % lanes
    let gains := pairGainsList.flatMap fun g => [g, g]
    let (sources, finalReads) := assignPairReplicas lanes fanout gains (List.replicate lanes 0)
    let maxReads := finalReads.foldl max 0
    let copies := ceilDiv maxReads fanout
    (copies, sources)
  else
    let effFanout := if complexOperand then max 1 ((fanout / 2) * 2) else fanout
    let copies := ceilDiv outputs (lanes * effFanout)
    let total := lanes * copies
    let sources := (List.range outputs).map fun i => i % total
    (copies, sources)

theorem assignPairReplicas_length (lanes fanout : Nat) (gs reads : List Nat) :
    (assignPairReplicas lanes fanout gs reads).1.length = gs.length := by
  induction gs generalizing reads with
  | nil => rfl
  | cons g gs ih => simp [assignPairReplicas, ih]

theorem assignPairReplicas_mod (lanes fanout : Nat) (gs reads : List Nat) :
    (assignPairReplicas lanes fanout gs reads).1.map (· % lanes) = gs.map (· % lanes) := by
  induction gs generalizing reads with
  | nil => rfl
  | cons g gs ih =>
      simp only [assignPairReplicas, List.map_cons, Nat.add_mul_mod_self_right, ih]

private theorem flatMap_pair_getElem (xs : List Nat) (p : Nat) (hp : p < xs.length) :
    (xs.flatMap fun g => [g, g])[2 * p]? = some xs[p] ∧
    (xs.flatMap fun g => [g, g])[2 * p + 1]? = some xs[p] := by
  induction xs generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
      cases p with
      | zero => simp
      | succ p =>
          have hp' : p < xs.length := by simpa using hp
          simpa [Nat.mul_succ, Nat.add_assoc] using ih p hp'

/-- CASPER-089 universal positive contract: for any positive lane count, complex
pair count, and fanout limit, both halves `2*p` and `2*p + 1` of every complex
output pair multiply by the exact same logical real gain (`src % lanes`). -/
theorem laneSources_pair_gains_intact (lanes pairs fanout p : Nat)
    (_hl : 0 < lanes) (hp : p < pairs) :
    let srcs := (laneSources lanes (2 * pairs) fanout false true).2
    srcs[2 * p]?.map (· % lanes) = srcs[2 * p + 1]?.map (· % lanes) := by
  dsimp only [laneSources, ite_true]
  let legacyCopies := ceilDiv (2 * pairs) (lanes * fanout)
  let readsPerGain := max 2 (ceilDiv (2 * pairs) (lanes * legacyCopies))
  let pairGainsList :=
    (List.range ((2 * pairs) / 2)).map fun k => ((2 * k + 1) / readsPerGain) % lanes
  let gains := pairGainsList.flatMap fun g => [g, g]
  have hhalf : (2 * pairs) / 2 = pairs := by omega
  have hplen : pairGainsList.length = pairs := by simp [pairGainsList, hhalf]
  have hmod := assignPairReplicas_mod lanes fanout gains (List.replicate lanes 0)
  have h2p : (assignPairReplicas lanes fanout gains (List.replicate lanes 0)).1[2 * p]?.map (· % lanes) =
      (gains.map (· % lanes))[2 * p]? := by
    rw [← List.getElem?_map, hmod]
  have h2p1 : (assignPairReplicas lanes fanout gains (List.replicate lanes 0)).1[2 * p + 1]?.map (· % lanes) =
      (gains.map (· % lanes))[2 * p + 1]? := by
    rw [← List.getElem?_map, hmod]
  change (assignPairReplicas lanes fanout gains (List.replicate lanes 0)).1[2 * p]?.map (· % lanes) =
    (assignPairReplicas lanes fanout gains (List.replicate lanes 0)).1[2 * p + 1]?.map (· % lanes)
  rw [h2p, h2p1, List.getElem?_map, List.getElem?_map]
  have hpair := flatMap_pair_getElem pairGainsList p (by omega)
  rw [hpair.1, hpair.2]

private theorem updateCount_length (reads : List Nat) (idx : Nat) :
    (updateCount reads idx).length = reads.length := by
  simp [updateCount]

private theorem getD_eq_getElem?_getD (xs : List Nat) (i : Nat) :
    xs.getD i 0 = (xs[i]?).getD 0 := by
  simp [List.getD]

private theorem updateCount_getD (reads : List Nat) (idx j : Nat) (hj : j < reads.length) :
    (updateCount reads idx).getD j 0 = reads.getD j 0 + if j = idx then 1 else 0 := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD]
  have hlen : j < (updateCount reads idx).length := by rw [updateCount_length]; exact hj
  simp only [updateCount, List.getElem?_mapIdx, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some, beq_iff_eq]
  split <;> omega

private theorem foldl_max_ge (xs : List Nat) (acc : Nat) :
    acc ≤ xs.foldl max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
      have h := ih (max acc y)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) h.1
      · exact h.2 x hmem

private theorem assignPairReplicas_monotone (lanes fanout : Nat) (gs reads : List Nat)
    (hlen : reads.length = lanes) :
    (assignPairReplicas lanes fanout gs reads).2.length = lanes ∧
    ∀ j < lanes, reads.getD j 0 ≤ (assignPairReplicas lanes fanout gs reads).2.getD j 0 := by
  induction gs generalizing reads with
  | nil => exact ⟨hlen, fun _ _ => Nat.le_refl _⟩
  | cons g gs ih =>
      simp only [assignPairReplicas]
      have hlen' : (updateCount reads g).length = lanes := by rw [updateCount_length]; exact hlen
      obtain ⟨hl2, hm2⟩ := ih (updateCount reads g) hlen'
      refine ⟨hl2, ?_⟩
      intro j hj
      have hstep := updateCount_getD reads g j (by omega)
      have hge := hm2 j hj
      omega

private theorem assignPairReplicas_count_bound (lanes fanout : Nat) (hf : 0 < fanout)
    (gs reads : List Nat) (hlen : reads.length = lanes) (hgs : ∀ g ∈ gs, g < lanes) :
    ∀ port,
      (assignPairReplicas lanes fanout gs reads).1.count port ≤
        fanout - (reads.getD (port % lanes) 0 - (port / lanes) * fanout) := by
  induction gs generalizing reads with
  | nil =>
      intro port
      simp [assignPairReplicas]
  | cons g gs ih =>
      intro port
      have hg : g < lanes := hgs g (List.mem_cons_self ..)
      have hgs' : ∀ x ∈ gs, x < lanes := fun x hx => hgs x (List.mem_cons_of_mem _ hx)
      have hlen' : (updateCount reads g).length = lanes := by rw [updateCount_length]; exact hlen
      have hrec := ih (updateCount reads g) hlen' hgs' port
      simp only [assignPairReplicas, List.count_cons, beq_iff_eq]
      let r := reads.getD g 0
      let p0 := g + (r / fanout) * lanes
      by_cases hp : p0 = port
      · subst hp
        have hmod : (g + (r / fanout) * lanes) % lanes = g := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
        have hdiv : (g + (r / fanout) * lanes) / lanes = r / fanout := by
          have hl : 0 < lanes := by omega
          rw [Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hg, Nat.zero_add]
        dsimp only [p0] at hrec ⊢
        rw [hmod, hdiv] at hrec ⊢
        rw [updateCount_getD reads g g (by omega)] at hrec
        simp only [ite_true] at hrec
        have hrem : r - (r / fanout) * fanout < fanout := by
          have hdm := Nat.div_add_mod r fanout
          have hlt := Nat.mod_lt r hf
          have hmul : (r / fanout) * fanout = fanout * (r / fanout) := Nat.mul_comm _ _
          omega
        have hge : (r / fanout) * fanout ≤ r := by
          have hdm := Nat.div_add_mod r fanout
          have hmul : (r / fanout) * fanout = fanout * (r / fanout) := Nat.mul_comm _ _
          omega
        change (assignPairReplicas lanes fanout gs (updateCount reads g)).1.count (g + r / fanout * lanes) +
            (if g + r / fanout * lanes = g + r / fanout * lanes then 1 else 0) ≤
          fanout - (r - r / fanout * fanout)
        simp only [ite_true]
        omega
      · dsimp only [p0, r] at hp
        simp only [hp, ite_false, Nat.add_zero]
        by_cases hmod : port % lanes = g
        · rw [hmod] at hrec ⊢
          rw [updateCount_getD reads g g (by omega)] at hrec
          simp only [ite_true] at hrec
          omega
        · have hl : 0 < lanes := by omega
          have hpm : port % lanes < lanes := Nat.mod_lt port hl
          rw [updateCount_getD reads g (port % lanes) (by omega)] at hrec
          simp only [hmod, ite_false, Nat.add_zero] at hrec
          exact hrec

/-- CASPER-089 fanout safety: every replicated physical port emitted by
`laneSources` in `pairGains = true` mode is driven by at most `fanout` lanes. -/
theorem laneSources_fanout_bound (lanes outputs fanout : Nat)
    (hl : 0 < lanes) (hf : 0 < fanout) (port : Nat) :
    (laneSources lanes outputs fanout false true).2.count port ≤ fanout := by
  dsimp only [laneSources, ite_true]
  let legacyCopies := ceilDiv outputs (lanes * fanout)
  let readsPerGain := max 2 (ceilDiv outputs (lanes * legacyCopies))
  let pairGainsList :=
    (List.range (outputs / 2)).map fun k => ((2 * k + 1) / readsPerGain) % lanes
  let gains := pairGainsList.flatMap fun g => [g, g]
  have hgs : ∀ g ∈ gains, g < lanes := by
    intro g hg
    simp only [gains, pairGainsList, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with ⟨_, ⟨_, _, rfl⟩, rfl | rfl⟩ <;> exact Nat.mod_lt _ hl
  have hbound := assignPairReplicas_count_bound lanes fanout hf gains (List.replicate lanes 0)
    (List.length_replicate ..) hgs port
  exact Nat.le_trans hbound (Nat.sub_le _ _)

structure Lane where
  index : Nat
  portA : Nat
  portB : Nat
  fieldA : Field
  fieldB : Field
  format : LaneFormat
  useCmult : Bool := false
  deriving DecidableEq, Repr

structure Resolved where
  parameters : Params
  lanes : List Lane
  fieldsA : List Field
  fieldsB : List Field
  replicationA : Nat
  replicationB : Nat
  replicaDelay : Nat
  inputDelay : Nat
  multDelay : Nat
  extraDelay : Nat
  addDelay : Nat
  convertDelay : Nat
  miscDelay : Option Nat
  deriving DecidableEq, Repr

def Resolved.dataDelay (r : Resolved) : Nat :=
  r.replicaDelay + r.inputDelay + r.multDelay + r.extraDelay + r.addDelay + r.convertDelay

def Resolved.inputPorts (r : Resolved) : List String :=
  if r.parameters.misc then ["a", "b", "misci"] else ["a", "b"]
def Resolved.outputPorts (r : Resolved) : List String :=
  if r.parameters.misc then ["a*b", "misco"] else ["a*b"]

/-- All three quantization codes `0, 1, 2` are valid in both fixed and floating
modes (`bus_mult_init.m:470`, CASPER-181 fixed). -/
def quantToken (token : Int) : Option Casper.CmultFamily.Quant :=
  if token = 0 then some .truncate else if token = 1 then some .roundAway
  else if token = 2 then some .roundEven else none

def overflowToken (token : Int) : Option Casper.CmultFamily.Overflow :=
  if token = 0 then some .wrap else if token = 1 then some .saturate
  else if token = 2 then some .flagError else none

structure Setup where
  a : Triplet
  b : Triplet
  out : Triplet
  quant : Matrix
  overflow : Matrix
  deriving DecidableEq, Repr

structure Expanded where
  a : Triplet
  b : Triplet
  out : Triplet
  quant : Matrix
  overflow : Matrix
  count : Nat
  countA : Nat
  countB : Nat
  duplicationA : Nat
  duplicationB : Nat
  sourcesA : List Nat
  sourcesB : List Nat
  deriving DecidableEq, Repr

/-- Floating-point setup (`bus_mult_init.m:149-183`) overrides widths, binary
points, types, and output descriptors to row vectors (CASPER-246, CASPER-248,
CASPER-181). Fixed mode rejects any active zero-width lane (CASPER-249). -/
def initialSetup (p : Params) : Except Issue Setup := do
  if p.floatingPoint then
    let floatWidth : Int ←
      if p.floatType == 2 then do
        if p.expWidth ≤ 0 then throw (.invalidFloatWidth "exp_width")
        if p.fracWidth ≤ 0 then throw (.invalidFloatWidth "frac_width")
        pure (p.expWidth + p.fracWidth)
      else pure 32
    if p.inputVecA ≤ 0 ∨ p.inputVecB ≤ 0 then throw .nonPositiveFloatingVector
    let na := p.inputVecA.toNat
    let nb := p.inputVecB.toNat
    let no := max na nb
    let a : Triplet := ⟨Matrix.row (List.replicate na floatWidth), .scalar 0, .scalar 0⟩
    let b : Triplet := ⟨Matrix.row (List.replicate nb floatWidth), .scalar 0, .scalar 0⟩
    let out : Triplet := ⟨Matrix.row (List.replicate no floatWidth), .scalar 0, .scalar 0⟩
    let (ov, q) :=
      if p.both then (fpCmultLabels p.overflow no, fpCmultLabels p.quantization no)
      else (.scalar 0, .scalar 0)
    pure ⟨a, b, out, q, ov⟩
  else
    if p.nBitsA.cells.any (· == 0) || p.nBitsB.cells.any (· == 0) then
      throw .zeroWidthLane
    pure ⟨⟨p.nBitsA, p.binPtA, p.typeA⟩, ⟨p.nBitsB, p.binPtB, p.typeB⟩,
      ⟨p.nBitsOut, p.binPtOut, p.typeOut⟩, p.quantization, p.overflow⟩

def expandParameters (p : Params) (s : Setup) : Except Issue Expanded := do
  let allMats := [s.a.widths, s.a.points, s.a.types, s.b.widths, s.b.points, s.b.types,
    s.out.widths, s.out.points, s.out.types, s.overflow, s.quant]
  if !allMats.all Matrix.isVector then throw .nonVectorDescriptor
  checkPositiveWidths s.a.widths "a"
  checkPositiveWidths s.b.widths "b"
  let a : Triplet := ⟨s.a.widths.toRow, s.a.points.toRow, s.a.types.toRow⟩
  let b : Triplet := ⟨s.b.widths.toRow, s.b.points.toRow, s.b.types.toRow⟩
  let out : Triplet := ⟨s.out.widths.toRow, s.out.points.toRow, s.out.types.toRow⟩
  let ov := s.overflow.toRow
  let q := s.quant.toRow
  checkSelector a.types "type_a" [0, 1, 2]
  checkSelector b.types "type_b" [0, 1, 2]
  checkSelector out.types "type_out" [0, 1]
  if !p.floatingPoint then
    checkSelector ov "overflow" [0, 1, 2]
    checkSelector q "quantization" [0, 1, 2]
  let la := (a.widths.length, a.points.length, a.types.length)
  let lb := (b.widths.length, b.points.length, b.types.length)
  let lo := (out.widths.length, out.points.length, out.types.length)
  let lq := q.length
  let lv := ov.length
  let ca ← componentCount [la.1, la.2.1, la.2.2] "a"
  let cb ← componentCount [lb.1, lb.2.1, lb.2.2] "b"
  let c := max ca cb
  if !p.floatingPoint then
    let coDesc ← componentCount [lo.1, lo.2.1, lo.2.2, lq, lv] "output"
    if coDesc = 0 ∨ c % coDesc != 0 then throw (.nonintegralReplication "output")
  let a ← completeTriplet a la ca "a"
  checkBooleanFormat a "a"
  let a ← if p.cmplxA && !p.cmplxB then doubleTriplet a (2 * ca) "a" else pure a
  let b ← completeTriplet b lb cb "b"
  checkBooleanFormat b "b"
  let b ← if p.cmplxB && !p.cmplxA then doubleTriplet b (2 * cb) "b" else pure b
  let o ← completeTriplet out lo c "output"
  let v ← replicateTo ov lv c "overflow"
  let q ← replicateTo q lq c "quantization"
  let o ← if p.mixed then doubleTriplet o (2 * c) "output" else pure o
  let v ← if p.mixed then doubleAsRow v (2 * c) "overflow" else pure v
  let q ← if p.mixed then doubleAsRow q (2 * c) "quantization" else pure q
  let ca := if p.cmplxA && !p.cmplxB then 2 * ca else ca
  let cb := if p.cmplxB && !p.cmplxA then 2 * cb else cb
  let co := if p.mixed then 2 * c else c
  let fan := if p.both then (p.maxFanout * 2).toNat else p.maxFanout.toNat
  if ca = 0 ∨ cb = 0 ∨ fan = 0 then throw .emptyFanoutDenominator
  let (da, sa) := laneSources ca co fan p.cmplxA (p.mixed && !p.cmplxA)
  let (db, sb) := laneSources cb co fan p.cmplxB (p.mixed && !p.cmplxB)
  let ea := a.repeatHoriz da
  let eb := b.repeatHoriz db
  if p.both && !p.floatingPoint then
    let isCmult (i : Nat) : Bool :=
      let ai := sa.getD i 0
      let bi := sb.getD i 0
      ea.types.linear ai == 1 && eb.types.linear bi == 1 && o.types.linear i == 1
    match (List.range co).find? (fun i =>
        isCmult i && decide (ea.widths.linear (sa.getD i 0) < ea.points.linear (sa.getD i 0))) with
    | some i => throw (.complexInputPoint "a" i)
    | none => pure ()
    match (List.range co).find? (fun i =>
        isCmult i && decide (eb.widths.linear (sb.getD i 0) < eb.points.linear (sb.getD i 0))) with
    | some i => throw (.complexInputPoint "b" i)
    | none => pure ()
    match (List.range co).find? (fun i =>
        isCmult i && decide (o.widths.linear i < o.points.linear i)) with
    | some i => throw (.complexOutputPoint i)
    | none => pure ()
  pure ⟨ea, eb, o, q, v, co, ca * da, cb * db, da, db, sa, sb⟩

def buildLane (p : Params) (e : Expanded) (a b : List Field) (i : Nat) :
    Except Issue Lane := do
  if e.out.types.cells.length ≤ i ∨ e.quant.cells.length ≤ i ∨ e.overflow.cells.length ≤ i then
    throw (.outputIndex i)
  let ot := e.out.types.linear i
  if ot != 0 && ot != 1 then throw (.outputType i)
  let q ← optionResult (quantToken (e.quant.linear i)) (.invalidSelector "quantization" i)
  let v ← optionResult (overflowToken (e.overflow.linear i)) (.invalidSelector "overflow" i)
  if e.out.widths.cells.length ≤ i ∨ e.out.points.cells.length ≤ i then throw (.outputIndex i)
  let ai ← optionResult e.sourcesA[i]? (.missingInputPort "a" i)
  let bi ← optionResult e.sourcesB[i]? (.missingInputPort "b" i)
  let af ← optionResult a[ai]? (.missingInputPort "a" ai)
  let bf ← optionResult b[bi]? (.missingInputPort "b" bi)
  let ow := e.out.widths.linear i
  let op := e.out.points.linear i
  let aw := if p.both then (e.a.widths.linear ai).toNat else af.width
  let bw := if p.both then (e.b.widths.linear bi).toNat else bf.width
  let ap := if p.both then e.a.points.linear ai else af.point
  let bp := if p.both then e.b.points.linear bi else bf.point
  let signedA := if p.both then e.a.types.linear ai == 1 else af.arith == 1
  let signedB := if p.both then e.b.types.linear bi == 1 else bf.arith == 1
  let signedOut := ot == 1
  let useCmult := p.both && (p.floatingPoint || (signedA && signedB && signedOut))
  if !p.floatingPoint then
    if useCmult then
      if ap < 0 ∨ (aw : Int) < ap then throw (.complexInputPoint "a" i)
      if bp < 0 ∨ (bw : Int) < bp then throw (.complexInputPoint "b" i)
      if op < 0 ∨ ow < op then throw (.complexOutputPoint i)
    else if p.both then
      if (aw : Int) < ap then throw (.expandPoint "a" i)
      if (bw : Int) < bp then throw (.expandPoint "b" i)
    if ow ≤ 0 ∨ ow < op then throw (.primitiveBoundary "fixed output format")
  let kind := if p.floatingPoint then
      (if p.both then ArithmeticMode.floatingComplex else .floatingScalar)
    else if p.both then .fixedComplex else .fixedScalar
  let fmt : LaneFormat :=
    { widthA := aw, widthB := bw, widthOut := ow.toNat,
      pointA := ap, pointB := bp, pointOut := op,
      signedA := signedA, signedB := signedB, signedOut := signedOut,
      quantization := q, overflow := v, floatFormat := p.floatFormat, mode := kind }
  pure ⟨i, ai, bi, af, bf, fmt, useCmult⟩

def buildLaneList (p : Params) (e : Expanded) (a b : List Field) :
    List Nat → Except Issue (List Lane)
  | [] => .ok []
  | i :: indices => do
      let lane ← buildLane p e a b i
      let rest ← buildLaneList p e a b indices
      pure (lane :: rest)

def buildLanes (p : Params) (e : Expanded) (a b : List Field) : Except Issue (List Lane) :=
  buildLaneList p e a b (List.range e.count)

def validMatrices (p : Params) : Bool :=
  [p.nBitsA, p.binPtA, p.typeA, p.nBitsB, p.binPtB, p.typeB,
   p.nBitsOut, p.binPtOut, p.typeOut, p.quantization, p.overflow].all Matrix.valid

def validImplementation (p : Params) : Bool :=
  p.multiplierImplementation == "behavioral HDL" ||
  p.multiplierImplementation == "embedded multiplier core" ||
  p.multiplierImplementation == "standard core"

/-- Resolved source construction for `bus_mult_init.m@6989d899`. -/
def resolve (p : Params) : Except Issue (Option Resolved) :=
  if !validMatrices p then .error .malformedResolvedArray
  else if isPlaceholder p then .ok none
  else if p.fanLatency < 0 then .error .negativeFanLatency
  else if p.maxFanout < 1 then .error .maxFanout
  else if p.multLatency < 0 then .error (.primitiveBoundary "negative multiplier latency")
  else if p.both && decide (p.addLatency < 0) then .error (.primitiveBoundary "negative adder latency")
  else if p.both && !p.floatingPoint && decide (p.convLatency < 0) then
    .error (.primitiveBoundary "negative converter latency")
  else if p.both && p.pipelineCmultEn && p.embedded && decide (p.pipelineLatency < 0) then
    .error (.primitiveBoundary "negative instantiated pipeline latency")
  else match initialSetup p with
    | .error e => .error e
    | .ok s => match expandParameters p s with
      | .error e => .error e
      | .ok e =>
        let ea := if p.both then
            Triplet.mk (e.a.widths.scale 2) (e.a.points.scale 0) (e.a.types.scale 0) else e.a
        let eb := if p.both then
            Triplet.mk (e.b.widths.scale 2) (e.b.points.scale 0) (e.b.types.scale 0) else e.b
        match expandFields ea "a" with
        | .error err => .error err
        | .ok af => match expandFields eb "b" with
          | .error err => .error err
          | .ok bf => match buildLanes p e af bf with
            | .error err => .error err
            | .ok lanes =>
              if !validImplementation p then
                .error (.primitiveBoundary "unknown multiplier implementation")
              else if p.floatingPoint && (p.floatType == 2) && decide (p.expWidth < 2 ∨ p.fracWidth < 2) then
                .error (.primitiveBoundary "custom floating format outside explicit bit codec")
              else .ok (some {
                parameters := p, lanes := lanes, fieldsA := af, fieldsB := bf,
                replicationA := e.duplicationA, replicationB := e.duplicationB,
                replicaDelay := p.replicationLatency, inputDelay := p.inputLatency,
                multDelay := p.multLatency.toNat, extraDelay := p.extraLatency,
                addDelay := if p.both then p.addLatency.toNat else 0,
                convertDelay := if p.both && !p.floatingPoint then p.convLatency.toNat else 0,
                miscDelay := if p.misc then some p.miscLatency.toNat else none })

theorem resolve_partition (p : Params) :
    (∃ issue, resolve p = .error issue) ∨ resolve p = .ok none ∨
      ∃ circuit, resolve p = .ok (some circuit) := by
  cases h : resolve p with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok r => cases r with
    | none => exact Or.inr (Or.inl rfl)
    | some r => exact Or.inr (Or.inr ⟨r, rfl⟩)

private theorem resolve_ok_some_elim (p : Params) (r : Resolved)
    (hr : resolve p = .ok (some r)) :
    ¬ (p.multLatency < 0) ∧
    (p.both = true → ¬ (p.addLatency < 0)) ∧
    (p.both = true → p.floatingPoint = false → ¬ (p.convLatency < 0)) ∧
    (∃ (ex : Expanded), ∃ af bf ls,
      expandFields (if p.both then Triplet.mk (ex.a.widths.scale 2) (ex.a.points.scale 0) (ex.a.types.scale 0) else ex.a) "a" = .ok af ∧
      expandFields (if p.both then Triplet.mk (ex.b.widths.scale 2) (ex.b.points.scale 0) (ex.b.types.scale 0) else ex.b) "b" = .ok bf ∧
      r = {
        parameters := p, lanes := ls, fieldsA := af, fieldsB := bf,
        replicationA := ex.duplicationA, replicationB := ex.duplicationB,
        replicaDelay := p.replicationLatency, inputDelay := p.inputLatency,
        multDelay := p.multLatency.toNat, extraDelay := p.extraLatency,
        addDelay := if p.both then p.addLatency.toNat else 0,
        convertDelay := if p.both && !p.floatingPoint then p.convLatency.toNat else 0,
        miscDelay := if p.misc then some p.miscLatency.toNat else none }) := by
  unfold resolve at hr
  cases h1 : validMatrices p
  · simp [h1] at hr
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
  cases h2 : isPlaceholder p
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases h3 : p.fanLatency < 0
    · simp [h3] at hr
    simp only [h3, ↓reduceIte] at hr
    by_cases h4 : p.maxFanout < 1
    · simp [h4] at hr
    simp only [h4, ↓reduceIte] at hr
    by_cases h5 : p.multLatency < 0
    · simp [h5] at hr
    simp only [h5, ↓reduceIte] at hr
    cases h6 : (p.both && decide (p.addLatency < 0))
    · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hr
      cases h7 : (p.both && !p.floatingPoint && decide (p.convLatency < 0))
      · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hr
        cases h8 : (p.both && p.pipelineCmultEn && p.embedded && decide (p.pipelineLatency < 0))
        · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hr
          cases hs : initialSetup p with
          | error e => simp [hs] at hr
          | ok s =>
            simp only [hs] at hr
            cases he : expandParameters p s with
            | error e => simp [he] at hr
            | ok ex =>
              simp only [he] at hr
              cases ha : expandFields (if p.both then Triplet.mk (ex.a.widths.scale 2) (ex.a.points.scale 0) (ex.a.types.scale 0) else ex.a) "a" with
              | error e => simp [ha] at hr
              | ok af =>
                simp only [ha] at hr
                cases hb : expandFields (if p.both then Triplet.mk (ex.b.widths.scale 2) (ex.b.points.scale 0) (ex.b.types.scale 0) else ex.b) "b" with
                | error e => simp [hb] at hr
                | ok bf =>
                  simp only [hb] at hr
                  cases hl : buildLanes p ex af bf with
                  | error e => simp [hl] at hr
                  | ok ls =>
                    simp only [hl] at hr
                    cases h9 : validImplementation p
                    · simp [h9] at hr
                    simp only [h9, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
                    cases h10 : (p.floatingPoint && (p.floatType == 2) && decide (p.expWidth < 2 ∨ p.fracWidth < 2))
                    · simp only [h10, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at hr
                      refine ⟨h5, ?_, ?_, ex, af, bf, ls, ha, hb, hr.symm⟩
                      · intro hboth hadd
                        simp [hboth, hadd] at h6
                      · intro hboth hfp hconv
                        simp [hboth, hfp, hconv] at h7
                    · rw [h10] at hr
                      simp at hr
        · simp [h8] at hr
      · simp [h7] at hr
    · simp [h6] at hr
  · simp [h2] at hr

/-- Universal misc/data alignment theorem (CASPER-088, CASPER-247, CASPER-384 fixed):
every resolved circuit with `misc = true` has `miscDelay = some dataDelay`. -/
theorem misc_aligned_with_data (p : Params) (r : Resolved)
    (hr : resolve p = .ok (some r)) (hm : p.misc = true) :
    r.miscDelay = some r.dataDelay := by
  obtain ⟨hml, hal, hcl, _, _, _, _, _, _, rfl⟩ := resolve_ok_some_elim p r hr
  simp only [Resolved.dataDelay, Params.miscLatency, hm, ite_true]
  congr 1
  cases hboth : p.both with
  | false =>
      simp only [Params.inputLatency, Params.extraLatency, hboth, Bool.false_and,
        Bool.false_eq_true, ite_false]
      omega
  | true =>
      have ha := hal hboth
      cases hfp : p.floatingPoint with
      | true =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
          omega
      | false =>
          have hc := hcl hboth hfp
          simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_true, ite_false]
          omega

/-- Universal CASPER-332 positive contract: no resolved circuit ever contains a
discarded (type 9) field on bus A or bus B. -/
theorem no_discard_fields_in_resolved (p : Params) (r : Resolved)
    (hr : resolve p = .ok (some r)) :
    (∀ f ∈ r.fieldsA, f.arith ≠ 9) ∧ (∀ f ∈ r.fieldsB, f.arith ≠ 9) := by
  have haux : ∀ (t : Triplet) (bus : String) (idxs : List Nat) (off : Nat) (fs : List Field),
      expandFieldList t bus idxs off = .ok fs → ∀ f ∈ fs, f.arith ≠ 9 := by
    intro t bus idxs
    induction idxs with
    | nil =>
        intro off fs hfs f hf
        simp [expandFieldList] at hfs
        cases hfs
        cases hf
    | cons i idxs ih =>
        intro off fs hfs
        unfold expandFieldList at hfs
        dsimp only at hfs
        by_cases hw : t.widths.linear i ≤ 0
        · simp [hw] at hfs
        simp only [hw, ↓reduceIte] at hfs
        by_cases htot : off + (t.widths.linear i).toNat > flintmax
        · simp [htot] at hfs
        simp only [htot, ↓reduceIte] at hfs
        by_cases hpt : t.widths.linear i < t.points.linear (if t.points.length = 1 then 0 else i)
        · simp [hpt] at hfs
        simp only [hpt, ↓reduceIte] at hfs
        let ty := t.types.linear (if t.types.length = 1 then 0 else i)
        by_cases hty : (ty != 0 && ty != 1 && ty != 2 && ty != 9) = true
        · simp [ty, hty] at hfs
        simp only [show (t.types.linear (if t.types.length = 1 then 0 else i) != 0 &&
            t.types.linear (if t.types.length = 1 then 0 else i) != 1 &&
            t.types.linear (if t.types.length = 1 then 0 else i) != 2 &&
            t.types.linear (if t.types.length = 1 then 0 else i) != 9) = false by
              cases hb : (ty != 0 && ty != 1 && ty != 2 && ty != 9) <;> simp_all [ty],
          Bool.false_eq_true, ↓reduceIte] at hfs
        by_cases hbool : (ty == 2 && (t.widths.linear i != 1 || t.points.linear (if t.points.length = 1 then 0 else i) != 0)) = true
        · simp [ty, hbool] at hfs
        simp only [show (t.types.linear (if t.types.length = 1 then 0 else i) == 2 &&
            (t.widths.linear i != 1 || t.points.linear (if t.points.length = 1 then 0 else i) != 0)) = false by
              cases hb : (ty == 2 && (t.widths.linear i != 1 || t.points.linear (if t.points.length = 1 then 0 else i) != 0)) <;> simp_all [ty],
          Bool.false_eq_true, ↓reduceIte] at hfs
        cases hrest : expandFieldList t bus idxs (off + (t.widths.linear i).toNat) with
        | error e => simp [hrest] at hfs
        | ok rest =>
            simp only [hrest, Except.ok.injEq] at hfs
            subst hfs
            have htail := ih _ rest hrest
            intro f hf
            by_cases hne : (ty != 9) = true
            · simp only [show (t.types.linear (if t.types.length = 1 then 0 else i) != 9) = true from hne,
                ↓reduceIte] at hf
              rcases List.mem_cons.mp hf with rfl | hmem
              · simp [ty] at hne; exact hne
              · exact htail f hmem
            · simp only [show (t.types.linear (if t.types.length = 1 then 0 else i) != 9) = false by
                  cases hb : (ty != 9) <;> simp_all [ty], Bool.false_eq_true, ↓reduceIte] at hf
              exact htail f hf
  have hfields : ∀ (t : Triplet) (bus : String) (fs : List Field),
      expandFields t bus = .ok fs → ∀ f ∈ fs, f.arith ≠ 9 := by
    intro t bus fs hfs
    unfold expandFields at hfs
    dsimp only at hfs
    by_cases hlen : ((t.points.length != t.widths.length && t.points.length != 1) ||
        (t.types.length != t.widths.length && t.types.length != 1)) = true
    · simp [hlen] at hfs
    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hfs
    exact haux t bus _ 0 fs hfs
  obtain ⟨_, _, _, _, af, bf, _, ha, hb, rfl⟩ := resolve_ok_some_elim p r hr
  exact ⟨hfields _ "a" af ha, hfields _ "b" bf hb⟩

theorem defaults_distinct : maskDefaults.cmplxA = true ∧ fallbackDefaults.cmplxA = false ∧
    maskDefaults.expWidth = 6 ∧ fallbackDefaults.expWidth = 8 ∧
    maskDefaults.fracWidth = 19 ∧ fallbackDefaults.fracWidth = 24 ∧
    maskDefaults.pipelineLatency = 0 ∧ fallbackDefaults.pipelineLatency = 2 := by decide

theorem mask_default_empty : resolve maskDefaults = .ok none := by decide
theorem fallback_default_empty : resolve fallbackDefaults = .ok none := by decide

def realWitness : Params :=
  { fallbackDefaults with
    nBitsA := .scalar 8, binPtA := .scalar 0,
    nBitsB := .scalar 8, binPtB := .scalar 0, cmplxB := false,
    nBitsOut := .scalar 16, binPtOut := .scalar 0 }

theorem real_witness_productive : ∃ r, resolve realWitness = .ok (some r) := by
  exact ⟨_, rfl⟩

theorem empty_before_fanout :
    resolve { maskDefaults with maxFanout := -3, multLatency := -4, fanLatency := -2 } =
      .ok none := by decide

/-- CASPER-010 positive contract: row and column vectors normalize to identical
row vectors before doubling, so `doubleAsRow` yields identical interleaving. -/
theorem row_column_mixed_identical (xs : List Int) :
    (Matrix.column xs).toRow = Matrix.row xs ∧
    doubleAsRow (Matrix.column xs).toRow (2 * xs.length) "a" =
      doubleAsRow (Matrix.row xs).toRow (2 * xs.length) "a" := by
  exact ⟨rfl, rfl⟩

theorem mixed_column_interleaving_witness :
    doubleAsRow (Matrix.column [3, 5]).toRow 4 "a" = .ok (.row [3, 3, 5, 5]) ∧
    doubleAsRow (Matrix.row [3, 5]).toRow 4 "a" = .ok (.row [3, 3, 5, 5]) := by decide

theorem resolve_column_row_mixed_identical :
    ∃ r1 r2,
      resolve { realWitness with
        nBitsA := .row [8, 6], binPtA := .row [2, 1],
        cmplxA := true, nBitsB := .scalar 8, cmplxB := false } = .ok (some r1) ∧
      resolve { realWitness with
        nBitsA := .column [8, 6], binPtA := .column [2, 1],
        cmplxA := true, nBitsB := .scalar 8, cmplxB := false } = .ok (some r2) ∧
      r1.fieldsA = r2.fieldsA ∧ r1.lanes = r2.lanes := by
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- CASPER-384 positive contract: negative `fan_latency` is rejected before
drawing instead of being clamped on data and subtracted from misc. -/
theorem negative_fan_latency_rejected :
    resolve { realWitness with fanLatency := -1 } = .error .negativeFanLatency := by decide

/-- CASPER-249 positive contracts: unequal nonscalar width vectors resolve
cleanly; partial-zero widths are rejected; floating mode overrides fixed zero
placeholder; all-zero nonscalar arrays clear cleanly. -/
theorem unequal_nonscalar_widths_resolve :
    ∃ r, resolve { realWitness with
      nBitsA := .row [8, 8], nBitsB := .row [8, 8, 8] } = .ok (some r) := by
  exact ⟨_, rfl⟩

theorem partial_zero_width_rejected :
    resolve { realWitness with nBitsA := .row [0, 8] } = .error .zeroWidthLane := by decide

theorem all_zero_nonscalar_placeholder_empty :
    resolve { realWitness with nBitsA := .row [0, 0], nBitsB := .row [8, 8, 8] } =
      .ok none := by decide

theorem floating_overrides_zero_placeholder :
    ∃ r, resolve { maskDefaults with floatingPoint := true } = .ok (some r) ∧
      r.lanes.length = 1 := by
  exact ⟨_, rfl, rfl⟩

/-- CASPER-181 positive contract: all three quantization codes `0, 1, 2` decode
cleanly and `fpCmultLabels` normalizes floating CC labels without carry-over. -/
theorem floating_quantization_all_codes_valid :
    quantToken 0 = some .truncate ∧
    quantToken 1 = some .roundAway ∧
    quantToken 2 = some .roundEven ∧
    fpCmultLabels (.row [1, 2, 99]) 4 = .row [1, 2, 0, 1] := by decide

/-- CASPER-332 positive contract: discard type `9` is rejected upfront before
`bus_expand` runs. -/
theorem discard_type9_rejected_upfront :
    resolve { realWitness with typeA := .scalar 9 } = .error (.invalidSelector "type_a" 0) ∧
    resolve { realWitness with typeB := .row [1, 9] } =
      .error (.invalidSelector "type_b" 1) := by decide

/-- CASPER-333 positive contract: invalid overflow/quantization/output codes at
any lane (including later lanes) are rejected upfront without inheriting a prior
lane's setting. -/
theorem invalid_selector_rejected_at_any_lane :
    resolve { realWitness with nBitsA := .row [8, 8], overflow := .row [1, 99] } =
      .error (.invalidSelector "overflow" 1) ∧
    resolve { realWitness with nBitsA := .row [8, 8], quantization := .row [0, 7] } =
      .error (.invalidSelector "quantization" 1) ∧
    resolve { realWitness with nBitsA := .row [8, 8], typeOut := .row [1, 2] } =
      .error (.invalidSelector "type_out" 1) := by decide

/-- `bus_expand_init.m` `flintmax = 2^53` cumulative slice offset guard. -/
theorem slice_offset_flintmax_rejected :
    resolve { realWitness with nBitsA := .row [2 ^ 53, 1] } =
      .error (.totalWidth "a" 1) := by decide

/-- Fixed signed `cmult` rejects negative binary points (matching `cmult_init.m`'s
`mask_integer(..., 'nonnegative')`), while unsigned `typed_complex_product` uses
`bus_expand` + `Convert` and accepts negative binary points. -/
theorem fixed_cmult_negative_bin_pt_rejected :
    resolve { realWitness with cmplxA := true, cmplxB := true, binPtA := .scalar (-1) } =
      .error (.complexInputPoint "a" 0) ∧
    (∃ r, resolve { realWitness with
      cmplxA := true, cmplxB := true,
      typeA := .scalar 0, binPtA := .scalar (-1) } = .ok (some r)) := by
  exact ⟨rfl, _, rfl⟩

/-! ### Raw MATLAB Value, `get_var`/`strcmp`, `same_state` v3, `reuse_block`, and Redraw Lifecycle -/

namespace Mask

inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq, Repr

inductive Part where
  | finite (value : Rat)
  | posInf | negInf | nan
  deriving DecidableEq, Repr

structure Number where
  re : Part
  im : Part := .finite 0
  deriving DecidableEq, Repr

/-- Evaluated MATLAB arrays in linear column-major order across all 11 numeric
and logical classes, UTF-16 char arrays, and arbitrary nested cell arrays. -/
inductive Value where
  | numeric (cls : Class) (shape : List Nat) (xs : List Number)
  | chars (shape : List Nat) (units : List UInt16)
  | text (s : String)
  | cell (shape : List Nat) (items : List Value)
  deriving Repr

def utf16 (s : String) : List UInt16 :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 65536 then [n.toUInt16]
    else [(55296 + (n - 65536) / 1024).toUInt16, (56320 + (n - 65536) % 1024).toUInt16]

def textSize (xs : List UInt16) : List Nat := if xs.isEmpty then [0, 0] else [1, xs.length]

def shape : Value → List Nat
  | .text s => textSize (utf16 s)
  | .numeric _ dims _ | .chars dims _ | .cell dims _ => dims

/-- MATLAB row character vector (`1 × len` or `0 × 0` for `''`). Rejects column
char arrays such as `['o'; 'n']` (`dims = [2, 1]`) and 2D char matrices. -/
def characterRow : Value → Option (List UInt16)
  | .text s => some (utf16 s)
  | .chars dims xs => if dims == textSize xs then some xs else none
  | _ => none

/-- Cell-element `strcmp(varname, names)` in `get_var` (`names = varargin(1:2:end)`)
and `ismember(drawing_args(1:2:end), {'overflow', 'quantization'})`:
matches ONLY row char entries and NEVER unwraps nested cells such as `{'k'}`. -/
def keyMatch (x : Value) (s : String) : Bool := characterRow x == some (utf16 s)

/-- Standalone `strcmp(x, s)` in scalar short-circuit `||` contexts
(`floating_point`, `pipeline_cmult_en`, `float_type`): matches row char OR
unwraps ONE level of a 1×1 scalar cell `{'on'}`; rejects nested `{{'on'}}` and
column char `['o'; 'n']` as `some false`; returns `none` (MATLAB short-circuit
error) on non-scalar cell arrays such as `{'on', 'off'}` or `{}`. -/
def strcmp (x : Value) (s : String) : Option Bool :=
  match x with
  | .cell dims xs =>
      if dims == [1, 1] && xs.length == 1 then some (xs.all (keyMatch · s)) else none
  | _ => some (keyMatch x s)

/-- Statement-level `if strcmp(x, s)` (used for `misc`, `cmplx_a`, `cmplx_b`,
and `multiplier_implementation`): unwraps one cell level without recursing, true
iff nonempty and all elements match. -/
def strcmpIf (x : Value) (s : String) : Bool :=
  match x with
  | .cell dims xs =>
      !dims.contains 0 && !xs.isEmpty && dims.prod == xs.length && xs.all (keyMatch · s)
  | _ => keyMatch x s

def number (n : Int) : Number := ⟨.finite n, .finite 0⟩
def num (n : Int) : Value := .numeric .double [1, 1] [number n]
def asCell (xs : List Value) : Value := .cell [1, xs.length] xs

inductive Canon where
  | leaf (cls : Option Class) (dims : List Nat) (data : List Number)
  | cell (dims : List Nat) (arity : Nat)
  deriving DecidableEq, Repr

def charKey (strict : Bool) (dims : List Nat) (xs : List UInt16) : List Canon :=
  [.leaf (if strict then none else some .double) dims (xs.map fun u => number u.toNat)]

def key (strict : Bool) : Value → List Canon
  | .text s => charKey strict (textSize (utf16 s)) (utf16 s)
  | .chars dims xs => charKey strict dims xs
  | .numeric cls dims xs => [.leaf (some (if strict then cls else .double)) dims xs]
  | .cell dims xs => .cell dims xs.length :: (xs.map (key strict)).flatten

def noNaN : Value → Bool
  | .numeric _ _ xs => xs.all fun z => z.re != .nan && z.im != .nan
  | .cell _ xs => (xs.map noNaN).all id
  | _ => true

def isequaln (x y : Value) : Bool := key false x == key false y
def isequal (x y : Value) : Bool := noNaN x && noNaN y && isequaln x y
def sameValues (x y : Value) : Bool := key true x == key true y

def pairList : List Value → List (Value × Value)
  | k :: v :: more => (k, v) :: pairList more
  | _ => []

def first (name : String) (args : List Value) : Option Value :=
  ((pairList args).find? (fun p => keyMatch p.1 name)).map Prod.snd

def depth : Value → Nat
  | .cell _ xs => 1 + (xs.map depth).foldl max 0
  | _ => 0

def missing : Value := .numeric .double [1, 1] [⟨.nan, .finite 0⟩]

def lookup (name : String) : Nat → List Value → Value
  | 0, _ => missing
  | fuel + 1, args =>
      match first name args with
      | some v => v
      | none => match first "defaults" args with
        | some (.cell _ defaults) => lookup name fuel defaults
        | _ => missing

/-- Exact `get_var.m`: searches keys `varargin(1:2:end)` via cell-element
`strcmp`, recurses into `'defaults'` on miss, returns `NaN` if absent. -/
def getVar (name : String) (args : List Value) : Value :=
  lookup name (depth (asCell args)) args

abbrev Pairs := List (String × Value)

def serialize (pairs : Pairs) : List Value := pairs.flatMap fun (k, v) => [.text k, v]

/-- Verbatim `defaults` cell from `casper_library/bus_mult_init.m:32-52`. -/
def defaults : Pairs :=
  [("drawing_revision", num 6), ("draw_version", num 10),
   ("drawing_version", num 4), ("block_version", num 8),
   ("n_bits_a", num 0), ("bin_pt_a", num 4), ("type_a", num 1), ("cmplx_a", .text "off"),
   ("n_bits_b", num 4), ("bin_pt_b", num 3), ("type_b", num 1), ("cmplx_b", .text "on"),
   ("n_bits_out", num 12), ("bin_pt_out", num 7), ("type_out", num 1),
   ("floating_point", .text "off"), ("float_type", .text "single"),
   ("exp_width", num 8), ("frac_width", num 24),
   ("input_vec_a", num 1), ("input_vec_b", num 1),
   ("pipeline_cmult_en", .text "off"), ("pipeline_latency", num 2),
   ("overflow", num 0), ("quantization", num 0), ("misc", .text "on"),
   ("mult_latency", num 3), ("add_latency", num 1), ("conv_latency", num 1),
   ("max_fanout", num 2), ("fan_latency", num 0),
   ("multiplier_implementation", .text "behavioral HDL")]

/-- Verbatim `MaskInitialization` callback parameter order from
`casper_library/casper_library_bus_initialize.m:454`. -/
def callbackOrder : List String :=
  ["n_bits_a", "bin_pt_a", "type_a", "cmplx_a",
   "n_bits_b", "bin_pt_b", "type_b", "cmplx_b",
   "n_bits_out", "bin_pt_out", "type_out",
   "floating_point", "float_type", "exp_width",
   "input_vec_a", "input_vec_b", "frac_width",
   "quantization", "overflow",
   "mult_latency", "add_latency", "conv_latency",
   "max_fanout", "pipeline_cmult_en", "pipeline_latency",
   "fan_latency", "multiplier_implementation", "misc"]

/-- Library mask defaults from `casper_library_bus_initialize.m:68-97,473-474`.
Evaluated `@` checkboxes/radios (`floating_point`, `float_type`,
`pipeline_cmult_en`) evaluate to numeric `0`/`1`; `&` fields stay char rows. -/
def maskFields : Pairs :=
  [("n_bits_a", num 0), ("bin_pt_a", num 4), ("type_a", num 1), ("cmplx_a", .text "on"),
   ("n_bits_b", num 4), ("bin_pt_b", num 3), ("type_b", num 1), ("cmplx_b", .text "on"),
   ("misc", .text "on"), ("floating_point", num 0), ("float_type", num 1),
   ("input_vec_a", num 1), ("input_vec_b", num 1),
   ("frac_width", num 19), ("exp_width", num 6),
   ("n_bits_out", num 12), ("bin_pt_out", num 7), ("type_out", num 1),
   ("quantization", num 0), ("overflow", num 0),
   ("mult_latency", num 3), ("add_latency", num 1), ("conv_latency", num 1),
   ("max_fanout", num 2), ("fan_latency", num 0),
   ("multiplier_implementation", .text "behavioral HDL"),
   ("pipeline_cmult_en", num 0), ("pipeline_latency", num 0)]

def callback (edits : Pairs) : Pairs :=
  callbackOrder.map fun name => (name, getVar name (serialize (edits ++ maskFields)))

def arguments (args : Pairs) : Pairs := ("defaults", asCell (serialize defaults)) :: args

/-- CASPER-041 fixed (`bus_mult_init.m:95-96`):
`strcmp(v, 'on') || isequal(v, 1)`. Accepts `'on'`, 1×1 `{'on'}`, numeric `1`,
and `logical(true)`. Rejects non-scalar cells via `none`. -/
def enabled (v : Value) : Option Bool :=
  (strcmp v "on").map fun b => b || isequal v (num 1)

/-- `bus_float_format.m:2`: `isequal(float_type, 2) || strcmp(float_type, 'custom')`. -/
def customFloat (v : Value) : Option Bool :=
  if isequal v (num 2) then some true else strcmp v "custom"

def integer (subject : Number) : Option Int :=
  match subject with
  | ⟨.finite q, .finite i⟩ => if i == 0 && q.den == 1 then some q.num else none
  | _ => none

def scalarInt (subject : Value) : Option Int :=
  match subject with
  | .numeric _ [1, 1] [v] => integer v
  | _ => none

def vectorShape (subject : List Nat) : Bool :=
  match subject with
  | [r, c] => r == 1 || c == 1
  | _ => false

def allZero (x : Value) : Bool :=
  (shape x).contains 0 || match x with
    | .numeric _ _ xs => xs.all (· == number 0)
    | .chars _ xs => xs.all (· == 0)
    | .text s => (utf16 s).all (· == 0)
    | _ => false

def matrixFromValue (v : Value) : Option Matrix := do
  let .numeric _ dims xs := v | none
  match dims with
  | [r, c] =>
      guard (r * c == xs.length)
      let vals ← xs.mapM integer
      pure ⟨r, c, vals⟩
  | _ => none

def implementationName (v : Value) : String :=
  (["behavioral HDL", "embedded multiplier core", "standard core"].find? (strcmpIf v)).getD ""

/-- Exact `drawing_args` key filtering (`bus_mult_init.m:167-172`): in floating
mode, strips raw `'overflow'` and `'quantization'` key-value pairs using
cell-element `ismember(drawing_args(1:2:end), {'overflow','quantization'})`
(which never unwraps nested cell keys); for floating CC, appends the normalized
`fp_cmult_labels` vectors. -/
def stripUnusedDrawingArgs : List Value → List Value
  | k :: v :: rest =>
      if keyMatch k "overflow" || keyMatch k "quantization" then
        stripUnusedDrawingArgs rest
      else k :: v :: stripUnusedDrawingArgs rest
  | rest => rest

def rowValue (xs : List Int) : Value := .numeric .double [1, xs.length] (xs.map number)

def drawingKey (fp both : Bool) (ovLabel qLabel : List Int) (args : Pairs) : List Value :=
  let base := serialize (arguments args)
  if fp then
    let stripped := stripUnusedDrawingArgs base
    if both then
      stripped ++ [.text "overflow", rowValue ovLabel, .text "quantization", rowValue qLabel]
    else stripped
  else base

inductive Reject where
  | maskType
  | control (name : String)
  | fanLatency | maxFanout | multLatency | addLatency | convLatency | pipelineLatency
  | expWidth | fracWidth | inputVec (side : String)
  | shape | descriptor
  | parameter (e : Issue)
  | emptyEvaluation
  deriving DecidableEq, Repr

def readInt (v : Value) (lo : Int) (e : Reject) : Except Reject Int := do
  let some n := scalarInt v | throw e
  if n < lo then throw e
  pure n

def decode (args : Pairs) : Except Reject Params := do
  let val := fun name => getVar name (serialize (arguments args))
  let some fp := enabled (val "floating_point") | throw (.control "floating_point")
  let some pipe := enabled (val "pipeline_cmult_en") | throw (.control "pipeline_cmult_en")
  let a := val "n_bits_a"
  let b := val "n_bits_b"
  if !fp && (allZero a || allZero b) then
    return { fallbackDefaults with floatingPoint := false, pipelineCmultEn := pipe }
  let fanLat ← readInt (val "fan_latency") 0 .fanLatency
  let maxFan ← readInt (val "max_fanout") 1 .maxFanout
  let ca := strcmpIf (val "cmplx_a") "on"
  let cb := strcmpIf (val "cmplx_b") "on"
  let both := ca && cb
  let impl := implementationName (val "multiplier_implementation")
  let emb := impl == "embedded multiplier core"
  let multLat ← readInt (val "mult_latency") 0 .multLatency
  let addLat ← if both then readInt (val "add_latency") 0 .addLatency else pure 1
  let convLat ← if both && !fp then readInt (val "conv_latency") 0 .convLatency else pure 0
  let pipeLat ← if both && emb && pipe then readInt (val "pipeline_latency") 0 .pipelineLatency else pure 0
  let custom ← if fp then
      match customFloat (val "float_type") with
      | some c => pure c
      | none => throw (.control "float_type")
    else pure false
  let ew ← if fp && custom then readInt (val "exp_width") 1 .expWidth else pure 8
  let fw ← if fp && custom then readInt (val "frac_width") 1 .fracWidth else pure 24
  let iva ← if fp then readInt (val "input_vec_a") 1 (.inputVec "a") else pure 1
  let ivb ← if fp then readInt (val "input_vec_b") 1 (.inputVec "b") else pure 1
  let readMat (k : String) : Except Reject Matrix :=
    match matrixFromValue (val k) with
    | some m => if m.isVector then pure m else throw .shape
    | none => throw .descriptor
  let fixedMat (k : String) : Except Reject Matrix :=
    if fp then pure (.scalar 0) else readMat k
  let fpOptMat (k : String) : Matrix :=
    match matrixFromValue (val k) with
    | some m => m
    | none => Matrix.row []
  let ov ← if fp then pure (fpOptMat "overflow") else readMat "overflow"
  let q ← if fp then pure (fpOptMat "quantization") else readMat "quantization"
  pure {
    nBitsA := ← fixedMat "n_bits_a"
    binPtA := ← fixedMat "bin_pt_a"
    typeA := ← fixedMat "type_a"
    cmplxA := ca
    nBitsB := ← fixedMat "n_bits_b"
    binPtB := ← fixedMat "bin_pt_b"
    typeB := ← fixedMat "type_b"
    cmplxB := cb
    nBitsOut := ← fixedMat "n_bits_out"
    binPtOut := ← fixedMat "bin_pt_out"
    typeOut := ← fixedMat "type_out"
    overflow := ov
    quantization := q
    floatingPoint := fp
    floatType := if custom then 2 else 1
    expWidth := ew
    fracWidth := fw
    inputVecA := iva
    inputVecB := ivb
    pipelineCmultEn := pipe
    pipelineLatency := pipeLat
    misc := strcmpIf (val "misc") "on"
    multLatency := multLat
    addLatency := addLat
    convLatency := convLat
    maxFanout := maxFan
    fanLatency := fanLat
    multiplierImplementation := impl }

structure Cache where
  version : Value := missing
  state : Option Nat := none
  snapshot : Value := missing
  parameters : Pairs := []
  persistent : Bool := false
  deriving Repr

abbrev Hash := Value → Nat

def sameStateRaw (hash : Hash) (saved : Cache) (keyVals : List Value) : Bool :=
  let snap := asCell keyVals
  isequal saved.version (num 3) &&
    saved.state == some (hash snap) &&
    sameValues saved.snapshot snap

def sameState (hash : Hash) (saved : Cache) (args : Pairs) : Bool :=
  sameStateRaw hash saved (serialize args)

def put (ps : Pairs) (p : String × Value) : Pairs :=
  ps.filter (fun old => old.1 != p.1) ++ [p]

/-- Exact `save_state.m` with optional separate drawing key: sets `state`,
`state_snapshot_version = 3`, `state_snapshot` (unless `library = true`), and
`parameters`; on separate-key hit, skips write iff `isequaln`, `same_state`, and
all parameter classes already match. -/
def saveWithKey (hash : Hash) (library : Bool) (keyVals : List Value) (args : Pairs) : Cache :=
  let params := args.foldl put []
  if library then { parameters := params, persistent := true }
  else ⟨num 3, some (hash (asCell keyVals)), asCell keyVals, params, true⟩

def save (hash : Hash) (library : Bool) (args : Pairs) : Cache :=
  saveWithKey hash library (serialize args) args

/-- Exact `invalidate_state.m` / `begin_bus_redraw.m`: clears ONLY `ud.state`
to `[]` (`none`), leaving `version`, `snapshot`, `parameters`, and `persistent`
intact so `same_state` misses while long mask values remain preserved. -/
def invalidate (saved : Cache) : Cache := { saved with state := none }

theorem collision_safe (hash : Hash) (saved : Cache) (args : Pairs)
    (h : sameState hash saved args = true) :
    isequal saved.version (num 3) = true ∧
    saved.state = some (hash (asCell (serialize args))) ∧
    key true saved.snapshot = key true (asCell (serialize args)) := by
  simp only [sameState, sameStateRaw, Bool.and_eq_true, beq_iff_eq, sameValues] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem invalidated_misses (hash : Hash) (saved : Cache) (args : Pairs) :
    sameState hash (invalidate saved) args = false := by
  simp [sameState, sameStateRaw, invalidate]

theorem invalidated_raw_misses (hash : Hash) (saved : Cache) (keyVals : List Value) :
    sameStateRaw hash (invalidate saved) keyVals = false := by
  simp [sameStateRaw, invalidate]

theorem invalidate_preserves_metadata (saved : Cache) :
    (invalidate saved).state = none ∧
    (invalidate saved).version = saved.version ∧
    (invalidate saved).snapshot = saved.snapshot ∧
    (invalidate saved).parameters = saved.parameters ∧
    (invalidate saved).persistent = saved.persistent :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem saved_hit (hash : Hash) (args : Pairs) :
    sameState hash (save hash false args) args = true := by
  simp [sameState, sameStateRaw, save, saveWithKey, isequal, isequaln, sameValues,
    noNaN, num, number]

def sameExact (hash : Hash) (saved : Cache) (args : Pairs) : Bool :=
  sameState hash saved args && saved.parameters.length == args.length &&
    args.all fun (name, x) => match saved.parameters.lookup name with
      | none => false
      | some y => match x, y with
        | .cell _ _, .cell _ _ => isequaln x y
        | _, _ => sameValues x y

/-- `reuse_block.m` handle resolution and reference matching. -/
structure Candidate where
  parent : String
  name : String
  handle : Nat
  source : String
  deriving Repr

def insertHandle (h : Nat) : List Nat → List Nat
  | [] => [h]
  | x :: xs => if h < x then h :: x :: xs else if h = x then x :: xs else x :: insertHandle h xs

def directHandles (parent name : String) (hits : List Candidate) : List Nat :=
  ((hits.filter fun c => c.parent == parent && c.name == name).map Candidate.handle).foldr insertHandle []

inductive Reuse where
  | create | replace | update | ambiguous
  deriving DecidableEq, Repr

def reuse (parent name ref : String) (hits : List Candidate) (force : Bool) : Reuse :=
  match directHandles parent name hits with
  | [] => .create
  | [h] =>
      let src := ((hits.find? fun c => c.handle == h).map Candidate.source).getD ""
      if force || (src.replace "\n" " ").toLower == ref.toLower then .update else .replace
  | _ => .ambiguous

/-- Delegated child subsystems created by `bus_mult_init.m`:
`repa`, `repb`, `a_debus`, `b_debus`, `cmult1..k`, and `a*b_bussify`. -/
inductive ChildId where
  | repA | repB | aDebus | bDebus | cmult (lane : Nat) | bussify
  deriving DecidableEq, Repr

def childBlockName : ChildId → String
  | .repA => "repa"
  | .repB => "repb"
  | .aDebus => "a_debus"
  | .bDebus => "b_debus"
  | .cmult i => "cmult" ++ toString (i + 1)
  | .bussify => "a*b_bussify"

def childBlockRef : ChildId → String
  | .repA | .repB => "casper_library_bus/bus_replicate"
  | .aDebus | .bDebus => "casper_library_flow_control/bus_expand"
  | .cmult _ => "casper_library_multipliers/cmult"
  | .bussify => "casper_library_flow_control/bus_create"

def expandKey (outputNum : Value) (fields : List Field) : Pairs :=
  [("defaults", asCell (serialize [
    ("mode", .text "divisions of equal size"), ("outputNum", num 2), ("outputWidth", num 8),
    ("outputBinaryPt", num 7), ("outputArithmeticType", num 1), ("outputToWorkspace", .text "off"),
    ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "off"),
    ("block_version", num 1), ("draw_version", num 3)])),
   ("mode", .text "divisions of arbitrary size"), ("outputNum", outputNum),
   ("outputWidth", rowValue (fields.map fun f => f.width)),
   ("outputBinaryPt", rowValue (fields.map Field.point)),
   ("outputArithmeticType", rowValue (fields.map Field.arith)),
   ("show_format", .text "on"), ("outputToWorkspace", .text "off"),
   ("variablePrefix", .text ""), ("outputToModelAsWell", .text "on")]

/-- Explicit parameter list passed by `bus_mult_init.m:490-501` to every
`casper_library_multipliers/cmult` child (CASPER-086 fixed: `floating_point`,
`float_type`, `exp_width`, `frac_width`, `pipeline_cmult_en`, and
`pipeline_latency` are ALWAYS passed on both fixed and floating paths). -/
def cmultChildParams (r : Resolved) (lane : Lane) : Pairs :=
  let floatEn := if r.parameters.floatingPoint then "on" else "off"
  let floatTypeSel :=
    if r.parameters.floatingPoint && r.parameters.floatType == 2 then "custom" else "single"
  let ew := if r.parameters.floatingPoint && r.parameters.floatType == 2 then r.parameters.expWidth else 8
  let fw := if r.parameters.floatingPoint && r.parameters.floatType == 2 then r.parameters.fracWidth else 24
  let pipeEn := if r.parameters.pipelineCmultEn then "on" else "off"
  [("n_bits_a", num lane.format.widthA), ("bin_pt_a", num lane.format.pointA),
   ("n_bits_b", num lane.format.widthB), ("bin_pt_b", num lane.format.pointB),
   ("n_bits_ab", num lane.format.widthOut), ("bin_pt_ab", num lane.format.pointOut),
   ("floating_point", .text floatEn), ("float_type", .text floatTypeSel),
   ("exp_width", num ew), ("frac_width", num fw),
   ("pipeline_cmult_en", .text pipeEn), ("pipeline_latency", num r.extraDelay),
   ("conjugated", .text "off"), ("async", .text "off"),
   ("multiplier_implementation", .text r.parameters.multiplierImplementation),
   ("in_latency", num r.inputDelay), ("mult_latency", num r.multDelay),
   ("add_latency", num r.addDelay), ("conv_latency", num r.convertDelay)]

def childKey (r : Resolved) (outputNum : Value) : ChildId → Pairs
  | .repA => [("replication", num r.replicationA), ("csp_latency", num r.replicaDelay),
      ("misc", .text "off")]
  | .repB => [("replication", num r.replicationB), ("csp_latency", num r.replicaDelay),
      ("misc", .text "off")]
  | .aDebus => expandKey outputNum r.fieldsA
  | .bDebus => expandKey outputNum r.fieldsB
  | .cmult i => match r.lanes[i]? with
      | some lane => cmultChildParams r lane
      | none => []
  | .bussify => [("defaults", asCell (serialize [("inputNum", num 2)])),
      ("inputNum", num r.lanes.length)]

/-- Apply `set_param` overrides to a reused child's parameter map: omitted
parameters are preserved verbatim (`reuse_block.m:135,143`), passed parameters
overwrite prior values. -/
def applyParamOverrides (prior overrides : Pairs) : Pairs :=
  overrides.foldl put prior

structure ChildState where
  cache : Cache
  params : Pairs
  outputNum : Value := num 2
  deriving Repr

def refreshChild (hash : Hash) (library : Bool) (childError : ChildId → Bool)
    (r : Resolved) (cid : ChildId) (prior : Option ChildState) : Option ChildState :=
  if childError cid then none
  else
    let outputNum := match prior with | some old => old.outputNum | none => num 2
    let args := childKey r outputNum cid
    let mergedParams := match prior with
      | some old => applyParamOverrides old.params args
      | none => args
    let fresh : ChildState := ⟨save hash library args, mergedParams, outputNum⟩
    match prior with
    | none => some fresh
    | some old =>
        let hit := match cid with
          | .aDebus | .bDebus => sameExact hash old.cache args
          | _ => sameState hash old.cache args
        some (if hit then old else fresh)

def activeChildren (r : Resolved) : List ChildId :=
  [.repA, .repB, .aDebus, .bDebus] ++
    (r.lanes.filter Lane.useCmult).map (fun l => .cmult l.index) ++
    [.bussify]

structure Editor where
  cache : Cache
  delegated : List (ChildId × ChildState)
  deriving Repr

structure Environment where
  hash : Hash
  library : Bool
  maskType : String
  badEmpty : String → Bool
  parent : String
  hits : List Candidate
  force : Bool
  childError : ChildId → Bool := fun _ => false

def evaluated (name : String) : Bool :=
  !["cmplx_a", "cmplx_b", "misc", "multiplier_implementation"].contains name &&
    callbackOrder.contains name

def emptyFailure (env : Environment) (args : Pairs) : Bool :=
  args.any fun (name, v) => (shape v).contains 0 && evaluated name && env.badEmpty name

def putChild (delegated : List (ChildId × ChildState)) (cid : ChildId) (st : ChildState) :
    List (ChildId × ChildState) :=
  delegated.filter (fun p => p.1 != cid) ++ [(cid, st)]

def oldChild (env : Environment) (old : Editor) (cid : ChildId) : Option ChildState :=
  if reuse env.parent (childBlockName cid) (childBlockRef cid) env.hits env.force == .update then
    old.delegated.lookup cid
  else none

/-- Sequential child folding matching `bus_mult_init.m` redraw order:
short-circuits on the first ambiguous `reuse_block` or child-side error,
preserving earlier completed child updates and halting later children. -/
def refreshChildren (env : Environment) (old : Editor) (r : Resolved) :
    List ChildId → List (ChildId × ChildState) → List (ChildId × ChildState) →
    Except (List (ChildId × ChildState)) (List (ChildId × ChildState))
  | [], _, completed => .ok completed
  | cid :: rest, current, completed =>
      if reuse env.parent (childBlockName cid) (childBlockRef cid) env.hits env.force == .ambiguous then
        .error current
      else match refreshChild env.hash env.library env.childError r cid (oldChild env old cid) with
        | none => .error current
        | some updated =>
            refreshChildren env old r rest (putChild current cid updated)
              (completed ++ [(cid, updated)])

inductive Action where
  | rejected (reason : Reject)
  | hit
  | redrawError
  | savedEmpty
  | generated (r : Resolved)
  deriving Repr

def validate (env : Environment) (args : Pairs) : Except Reject (Params × Option Resolved) := do
  if env.maskType != "bus_mult" then throw .maskType
  let p ← decode args
  match resolve p with
  | .error e => throw (.parameter e)
  | .ok opt =>
      if emptyFailure env (arguments args) then throw .emptyEvaluation
      pure (p, opt)

def redraw (env : Environment) (old : Editor) (args : Pairs) (keyVals : List Value)
    (opt : Option Resolved) : Action × Editor :=
  let expired := invalidate old.cache
  let done := saveWithKey env.hash env.library keyVals (arguments args)
  match opt with
  | none => (.savedEmpty, ⟨done, []⟩)
  | some r =>
      match refreshChildren env old r (activeChildren r) old.delegated [] with
      | .error partialDelegated => (.redrawError, ⟨expired, partialDelegated⟩)
      | .ok updated => (.generated r, ⟨done, updated⟩)

def resolvedKeyVals (p : Params) (opt : Option Resolved) (args : Pairs) : List Value :=
  let ovLabels : List Int := match opt with
    | some r => r.lanes.map fun (l : Lane) => match l.format.overflow with
        | .wrap => 0 | .saturate => 1 | .flagError => 2
    | none => []
  let qLabels : List Int := match opt with
    | some r => r.lanes.map fun (l : Lane) => match l.format.quantization with
        | .truncate => 0 | .roundAway => 1 | .roundEven => 2
    | none => []
  drawingKey p.floatingPoint p.both ovLabels qLabels args

def runInit (env : Environment) (old : Editor) (args : Pairs) : Action × Editor :=
  match validate env args with
  | .error e => (.rejected e, old)
  | .ok (p, opt) =>
      let keyVals := resolvedKeyVals p opt args
      if sameStateRaw env.hash old.cache keyVals then
        if p.floatingPoint then
          let updatedCache := saveWithKey env.hash env.library keyVals (arguments args)
          (.hit, { old with cache := updatedCache })
        else (.hit, old)
      else redraw env old args keyVals opt

theorem rejection_preserves (env : Environment) (old : Editor) (args : Pairs) (e : Reject)
    (h : validate env args = .error e) :
    runInit env old args = (.rejected e, old) := by
  simp [runInit, h]

/-- Non-vacuous universal cache invalidation theorem: for EVERY `old : Editor`
(including populated caches with `old.cache.state = some _`), any `.redrawError`
invalidates `old.cache` (`state := none`, preserving snapshot/parameters). -/
theorem failure_expires (env : Environment) (old : Editor) (args : Pairs)
    (h : (runInit env old args).1 = .redrawError) :
    (runInit env old args).2.cache = invalidate old.cache := by
  unfold runInit at *
  cases hv : validate env args with
  | error e => simp [hv] at h
  | ok po =>
      rcases po with ⟨p, opt⟩
      simp only [hv] at h ⊢
      cases hs : sameStateRaw env.hash old.cache (resolvedKeyVals p opt args) with
      | true =>
          simp only [hs, ite_true] at h
          split at h <;> cases h
      | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, redraw] at h ⊢
          cases opt with
          | none => simp at h
          | some r =>
              simp only [] at h ⊢
              cases hr : refreshChildren env old r (activeChildren r) old.delegated [] with
              | error pd => simp
              | ok upd => simp [hr] at h

/-! ### Key Proofs: 11-class values, UTF-16, `±∞`, imag-NaN, standalone vs cell-element `strcmp`,
`get_var`, `same_state` v3, `reuse_block`, CASPER-041, CASPER-086, and short-circuit child errors -/

theorem class_change_misses (a b : Class) (h : a ≠ b) (dims : List Nat) (xs : List Number) :
    sameValues (.numeric a dims xs) (.numeric b dims xs) = false := by
  simp [sameValues, key, h]

theorem empty_shapes (cls : Class) (dims other : List Nat) :
    sameValues (.numeric cls dims []) (.numeric cls other []) = true ↔ dims = other := by
  simp [sameValues, key]

theorem text_code_units (s : String) :
    sameValues (.text s) (.chars (textSize (utf16 s)) (utf16 s)) = true ∧
    keyMatch (.chars (textSize (utf16 s)) (utf16 s)) s = true ∧
    strcmp (.chars (textSize (utf16 s)) (utf16 s)) s = some true := by
  simp [sameValues, key, strcmp, keyMatch, characterRow]

theorem unicode_surrogate_pairs :
    utf16 "Aλ😀" = [65, 955, 55357, 56832] := by decide

theorem nan_and_inf_parts :
    let x := Value.numeric .single [1, 1] [⟨.finite 1, .nan⟩]
    let y := Value.numeric .single [1, 1] [⟨.finite 2, .nan⟩]
    isequal x x = false ∧ isequaln x x = true ∧ sameValues x y = false ∧
    isequaln (.numeric .double [1, 1] [⟨.posInf, .finite 0⟩])
      (.numeric .double [1, 1] [⟨.negInf, .finite 0⟩]) = false := by
  simp only [isequal, noNaN, isequaln, sameValues, key]
  decide

theorem snapshot_collision :
    let a : Pairs := [("x", asCell [asCell [num 1]])]
    let b : Pairs := [("x", asCell [asCell [.numeric .uint8 [1, 1] [number 1]]])]
    sameState (fun _ => 7) (save (fun _ => 7) false a) b = false := by
  simp only [sameState, sameStateRaw, isequal, isequaln, noNaN, save, saveWithKey,
    Bool.false_eq_true, ↓reduceIte, sameValues, serialize,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, asCell, num, key,
    List.map_cons, List.map_nil]
  decide

/-- Checkpoint 1 (cell-element `strcmp` in `get_var`): matches row char keys in
recursive defaults, ignores value positions, NEVER unwraps nested `{'k'}`, and
rejects column char arrays (`[2, 1]`). -/
theorem getVar_recursive_defaults :
    getVar "k" [.text "defaults", asCell [.text "defaults", asCell
      [.text "x", .text "k", .chars [1, 1] [107], num 2, .text "k", num 9]]] = num 2 := by
  simp only [getVar, asCell, num, depth, List.map_cons, List.map_nil]
  rfl

theorem getVar_no_nested_cell_key :
    getVar "k" [asCell [.text "k"], num 1, .text "k", num 2] = num 2 := by
  simp only [getVar, asCell, num, depth, List.map_cons, List.map_nil]
  rfl

theorem getVar_no_column_char_key :
    getVar "on" [.chars [2, 1] [111, 110], num 1, .text "on", num 2] = num 2 := by
  simp only [getVar, asCell, num, depth, List.map_cons, List.map_nil]
  rfl

/-- Checkpoint 1 (cell-element `ismember` in floating `drawing_args`): strips
row char `'overflow'` and `'quantization'` keys, NEVER unwraps nested cell keys
such as `{'overflow'}`. -/
theorem floating_drawing_args_strips_raw_overflow_quant :
    stripUnusedDrawingArgs [.text "overflow", num 1, asCell [.text "overflow"], num 2,
      .text "quantization", num 2, .text "misc", .text "on"] =
      [asCell [.text "overflow"], num 2, .text "misc", .text "on"] := by
  simp only [stripUnusedDrawingArgs, keyMatch, characterRow, textSize, utf16]
  rfl

/-- Checkpoint 1 + CASPER-041 positive contract (standalone `strcmp` + `isequal`):
evaluated library-mask checkboxes (`numeric 1`, `logical true`) AND 1×1 scalar
cells `{'on'}` / `{'custom'}` enable floating-point and pipeline modes. -/
theorem evaluated_checkbox_mask_reachable :
    enabled (.numeric .double [1, 1] [number 1]) = some true ∧
    enabled (.numeric .logical [1, 1] [number 1]) = some true ∧
    enabled (.numeric .uint8 [1, 1] [number 1]) = some true ∧
    enabled (.numeric .double [1, 1] [number 0]) = some false ∧
    enabled (.text "on") = some true ∧
    customFloat (.numeric .double [1, 1] [number 2]) = some true ∧
    customFloat (.text "custom") = some true := by
  simp only [enabled, customFloat, strcmp, keyMatch, characterRow, isequal, isequaln,
    noNaN, key, num, number, textSize, utf16]
  decide

theorem scalar_cell_controls_accepted :
    strcmp (asCell [.text "on"]) "on" = some true ∧
    strcmp (asCell [.text "custom"]) "custom" = some true ∧
    enabled (asCell [.text "on"]) = some true ∧
    customFloat (asCell [.text "custom"]) = some true ∧
    strcmpIf (asCell [.text "embedded multiplier core"]) "embedded multiplier core" = true := by
  simp only [enabled, customFloat, strcmp, strcmpIf, keyMatch, characterRow, isequal, isequaln,
    noNaN, key, num, number, asCell, textSize, utf16, List.all_cons, List.all_nil, List.map_cons,
    List.map_nil]
  decide

/-- Checkpoint 1 negative contract (standalone `strcmp`): nested `{{'on'}}` and
column char `['o'; 'n']` (`dims = [2, 1]`) evaluate to `some false` (never
unwrapped twice or treated as row char); non-scalar cells (`{'on', 'off'}`, `{}`)
return `none` (MATLAB short-circuit error). -/
theorem nested_cell_control_rejected_as_false :
    strcmp (asCell [asCell [.text "on"]]) "on" = some false ∧
    enabled (asCell [asCell [.text "on"]]) = some false ∧
    strcmp (.chars [2, 1] [111, 110]) "on" = some false ∧
    enabled (.chars [2, 1] [111, 110]) = some false ∧
    strcmpIf (asCell [asCell [.text "on"]]) "on" = false ∧
    strcmpIf (.chars [2, 1] [111, 110]) "on" = false := by
  simp only [enabled, strcmp, strcmpIf, keyMatch, characterRow, isequal, isequaln,
    noNaN, key, num, number, asCell, textSize, utf16, List.all_cons, List.all_nil, List.map_cons,
    List.map_nil]
  decide

theorem nonscalar_cell_control_error :
    strcmp (asCell [.text "on", .text "off"]) "on" = none ∧
    enabled (asCell [.text "on", .text "off"]) = none ∧
    enabled (.cell [0, 0] []) = none ∧
    customFloat (asCell [.text "custom", .text "single"]) = none := by
  simp only [enabled, customFloat, strcmp, isequal, isequaln, noNaN, key, num, number, asCell,
    List.map_cons, List.map_nil]
  decide

/-- CASPER-086 positive contract: every `cmult` child instantiated by
`bus_mult_init.m` explicitly sets all 6 floating/pipeline parameters, so reusing
an existing floating `cmult` in fixed mode completely overwrites stale floating
configuration (`floating_point`, `float_type`, `exp_width`, `frac_width`,
`pipeline_cmult_en`, `pipeline_latency`). -/
theorem cmult_child_explicit_float_fields (r : Resolved) (lane : Lane) :
    let ps := cmultChildParams r lane
    (ps.lookup "floating_point").isSome ∧
    (ps.lookup "float_type").isSome ∧
    (ps.lookup "exp_width").isSome ∧
    (ps.lookup "frac_width").isSome ∧
    (ps.lookup "pipeline_cmult_en").isSome ∧
    (ps.lookup "pipeline_latency").isSome := by
  simp [cmultChildParams, List.lookup]

theorem cmult_fixed_overwrites_floating_settings :
    let fixedP : Params := { realWitness with cmplxA := true, cmplxB := true }
    match resolve fixedP with
    | .ok (some r) =>
        match r.lanes[0]? with
        | some lane =>
            let staleFloating : Pairs :=
              [("floating_point", .text "on"), ("float_type", .text "custom"),
               ("exp_width", num 6), ("frac_width", num 19),
               ("pipeline_cmult_en", .text "on"), ("pipeline_latency", num 5)]
            let updated := applyParamOverrides staleFloating (cmultChildParams r lane)
            updated.lookup "floating_point" = some (.text "off") ∧
            updated.lookup "float_type" = some (.text "single") ∧
            updated.lookup "exp_width" = some (num 8) ∧
            updated.lookup "frac_width" = some (num 24) ∧
            updated.lookup "pipeline_cmult_en" = some (.text "off") ∧
            updated.lookup "pipeline_latency" = some (num 0)
        | none => False
    | _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `reuse_block` preserved omitted `outputNum` on `a_debus` (`bus_expand`):
matching live `outputNum = 4` hits `same_state_exact`; mismatched live
`outputNum = 4` against cached `2` misses and saves `4`. -/
theorem reused_expand_preserved_outputNum_hit (hash : Hash) (r : Resolved)
    (priorParams : Pairs) :
    let old : ChildState := ⟨save hash false (expandKey (num 4) r.fieldsA), priorParams, num 4⟩
    refreshChild hash false (fun _ => false) r .aDebus (some old) = some old := by
  dsimp only [refreshChild, childKey]
  have hhit : sameExact hash (save hash false (expandKey (num 4) r.fieldsA))
      (expandKey (num 4) r.fieldsA) = true := by
    have hstate := saved_hit hash (expandKey (num 4) r.fieldsA)
    have hfold : (expandKey (num 4) r.fieldsA).foldl put [] = expandKey (num 4) r.fieldsA := by
      simp [expandKey, put]
    unfold sameExact
    rw [hstate]
    dsimp only [save, saveWithKey]
    rw [hfold]
    simp [expandKey, asCell, num, rowValue, List.lookup, sameValues, isequaln]
  simp [hhit]

theorem reused_expand_preserved_outputNum_miss (hash : Hash) (r : Resolved)
    (priorParams : Pairs) :
    let old : ChildState := ⟨save hash false (expandKey (num 2) r.fieldsA), priorParams, num 4⟩
    refreshChild hash false (fun _ => false) r .aDebus (some old) =
      some ⟨save hash false (expandKey (num 4) r.fieldsA),
            applyParamOverrides priorParams (expandKey (num 4) r.fieldsA), num 4⟩ := by
  dsimp only [refreshChild, childKey]
  have hmiss : sameExact hash (save hash false (expandKey (num 2) r.fieldsA))
      (expandKey (num 4) r.fieldsA) = false := by
    have hsnap : sameValues (asCell (serialize (expandKey (num 2) r.fieldsA)))
        (asCell (serialize (expandKey (num 4) r.fieldsA))) = false := by
      simp [sameValues, serialize, expandKey, asCell, key, charKey, textSize, utf16, num, number]
    simp [sameExact, sameState, sameStateRaw, save, saveWithKey, hsnap]
  simp [hmiss]

/-- Checkpoint 2 (non-vacuous cache-clearing proof on child error): starts from
a POPULATED cache (`oldCache.state = some 1`, non-empty `parameters` and
`snapshot`), proves `b_debus` child error short-circuits after updating `repa`,
`repb`, and `a_debus`, halts `a*b_bussify`, sets `res.2.cache = invalidate oldCache`
(`state = none` while preserving snapshot/parameters), and causes `sameState` to miss. -/
theorem redraw_child_short_circuit_error :
    match resolve realWitness with
    | .ok (some r) =>
        let oldArgs : Pairs := [("n_bits_a", num 8), ("misc", .text "on")]
        let oldCache : Cache := save (fun _ => 1) false (arguments oldArgs)
        let oldA : ChildState := ⟨{}, [], num 2⟩
        let oldB : ChildState := ⟨{}, [], num 2⟩
        let oldBus : ChildState := ⟨{}, [], num 2⟩
        let old : Editor := ⟨oldCache, [(.aDebus, oldA), (.bDebus, oldB), (.bussify, oldBus)]⟩
        let env : Environment :=
          { hash := fun _ => 1, library := false, maskType := "bus_mult",
            badEmpty := fun _ => false, parent := "top", hits := [], force := false,
            childError := fun cid => cid == .bDebus }
        let res := redraw env old oldArgs (serialize (arguments oldArgs)) (some r)
        oldCache.state = some 1 ∧
        res.1 = .redrawError ∧
        res.2.cache.state = none ∧
        res.2.cache.snapshot = oldCache.snapshot ∧
        res.2.cache.parameters = oldCache.parameters ∧
        sameState env.hash res.2.cache (arguments oldArgs) = false ∧
        (res.2.delegated.lookup .aDebus).isSome ∧
        res.2.delegated.lookup .bDebus = some oldB ∧
        res.2.delegated.lookup .bussify = some oldBus
    | _ => False := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  exact invalidated_misses _ _ _

/-- Checkpoint 2 (non-vacuous cache-clearing proof on ambiguous `reuse_block`):
starts from a POPULATED cache, proves ambiguous `b_debus` short-circuits after
`a_debus`, halts `a*b_bussify`, and invalidates `oldCache` while preserving its
metadata. -/
theorem redraw_child_short_circuit_ambiguous :
    match resolve realWitness with
    | .ok (some r) =>
        let oldArgs : Pairs := [("n_bits_a", num 8), ("misc", .text "on")]
        let oldCache : Cache := save (fun _ => 1) false (arguments oldArgs)
        let oldBus : ChildState := ⟨{}, [], num 2⟩
        let old : Editor := ⟨oldCache, [(.bussify, oldBus)]⟩
        let env : Environment :=
          { hash := fun _ => 1, library := false, maskType := "bus_mult",
            badEmpty := fun _ => false, parent := "top",
            hits := [⟨"top", "b_debus", 1, "casper_library_flow_control/bus_expand"⟩,
                     ⟨"top", "b_debus", 2, "casper_library_flow_control/bus_expand"⟩],
            force := false }
        let res := redraw env old oldArgs (serialize (arguments oldArgs)) (some r)
        oldCache.state = some 1 ∧
        res.1 = .redrawError ∧
        res.2.cache.state = none ∧
        res.2.cache.parameters = oldCache.parameters ∧
        sameState env.hash res.2.cache (arguments oldArgs) = false ∧
        (res.2.delegated.lookup .aDebus).isSome ∧
        res.2.delegated.lookup .bDebus = none ∧
        res.2.delegated.lookup .bussify = some oldBus
    | _ => False := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  exact invalidated_misses _ _ _

theorem saved_raw_hit (hash : Hash) (keyVals : List Value) (args : Pairs) :
    sameStateRaw hash (saveWithKey hash false keyVals args) keyVals = true := by
  simp [sameStateRaw, saveWithKey, isequal, isequaln, sameValues, noNaN, num, number]

private theorem decode_depth_eval (args : Pairs) (fuel : Nat)
    (h : depth (asCell (serialize (arguments args))) = fuel) (name : String) :
    getVar name (serialize (arguments args)) = lookup name fuel (serialize (arguments args)) := by
  rw [getVar, h]

private theorem isequal_cell_num (dims : List Nat) (xs : List Value) (n : Int) :
    isequal (.cell dims xs) (num n) = false := by
  have hk : isequaln (.cell dims xs) (num n) = false := by
    simp [isequaln, key, num]
  simp [isequal, hk]

private theorem enabled_of_text (s : String) :
    enabled (.text s) = some (utf16 s == utf16 "on" ||
      (charKey false (textSize (utf16 s)) (utf16 s) == [.leaf (some .double) [1, 1] [number 1]])) := by
  have h1 : noNaN (num 1) = true := by simp [noNaN, num, number]
  simp only [enabled, isequal, h1]
  simp [isequaln, noNaN, key, num, strcmp, keyMatch, characterRow]

private theorem enabled_of_num_one : enabled (num 1) = some true := by
  simp only [enabled, strcmp, keyMatch, characterRow, Option.map_some, isequal, noNaN,
    isequaln, key, num, number]
  decide

private theorem enabled_of_cell (dims : List Nat) (xs : List Value) :
    enabled (.cell dims xs) =
      if dims == [1, 1] && xs.length == 1 then some (xs.all (keyMatch · "on")) else none := by
  simp only [enabled, isequal_cell_num, Bool.or_false, strcmp]
  split <;> rfl

private theorem customFloat_of_num_one : customFloat (num 1) = some false := by
  simp only [customFloat, strcmp, keyMatch, characterRow, isequal, noNaN,
    isequaln, key, num, number]
  decide

private theorem customFloat_of_cell (dims : List Nat) (xs : List Value) :
    customFloat (.cell dims xs) =
      if dims == [1, 1] && xs.length == 1 then some (xs.all (keyMatch · "custom")) else none := by
  simp only [customFloat, isequal_cell_num, Bool.false_eq_true, ↓reduceIte, strcmp]

/-- CASPER-041 end-to-end through `Mask.decode`: library mask evaluated
checkboxes (`num 1` for `floating_point` and `pipeline_cmult_en`) enable
floating-point mode and complex-multiplier pipelining; non-scalar cell arrays
in either control fail with `.control`. -/
theorem decode_evaluated_mask_checkboxes :
    (∃ p, decode [("floating_point", num 1), ("pipeline_cmult_en", num 1),
                  ("cmplx_a", .text "on"), ("cmplx_b", .text "on"),
                  ("float_type", num 1)] = .ok p ∧
      p.floatingPoint = true ∧ p.pipelineCmultEn = true) ∧
    decode [("floating_point", asCell [.text "on", .text "off"])] =
      .error (.control "floating_point") ∧
    decode [("pipeline_cmult_en", asCell [.text "on", .text "off"])] =
      .error (.control "pipeline_cmult_en") ∧
    decode [("floating_point", num 1), ("float_type", asCell [.text "custom", .text "single"])] =
      .error (.control "float_type") := by
  let a1 : Pairs := [("floating_point", num 1), ("pipeline_cmult_en", num 1),
    ("cmplx_a", .text "on"), ("cmplx_b", .text "on"), ("float_type", num 1)]
  let a2 : Pairs := [("floating_point", asCell [.text "on", .text "off"])]
  let a3 : Pairs := [("pipeline_cmult_en", asCell [.text "on", .text "off"])]
  let a4 : Pairs := [("floating_point", num 1), ("float_type", asCell [.text "custom", .text "single"])]
  have hd1 : depth (asCell (serialize (arguments a1))) = 2 := by
    simp only [a1, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd2 : depth (asCell (serialize (arguments a2))) = 2 := by
    simp only [a2, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd3 : depth (asCell (serialize (arguments a3))) = 2 := by
    simp only [a3, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd4 : depth (asCell (serialize (arguments a4))) = 2 := by
    simp only [a4, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf1 : lookup "floating_point" 2 (serialize (arguments a1)) = num 1 := rfl
  have hp1 : lookup "pipeline_cmult_en" 2 (serialize (arguments a1)) = num 1 := rfl
  have ht1 : lookup "float_type" 2 (serialize (arguments a1)) = num 1 := rfl
  have hf2 : lookup "floating_point" 2 (serialize (arguments a2)) =
      .cell [1, 2] [.text "on", .text "off"] := rfl
  have hf3 : lookup "floating_point" 2 (serialize (arguments a3)) = .text "off" := rfl
  have hp3 : lookup "pipeline_cmult_en" 2 (serialize (arguments a3)) =
      .cell [1, 2] [.text "on", .text "off"] := rfl
  have hf4 : lookup "floating_point" 2 (serialize (arguments a4)) = num 1 := rfl
  have hp4 : lookup "pipeline_cmult_en" 2 (serialize (arguments a4)) = .text "off" := rfl
  have ht4 : lookup "float_type" 2 (serialize (arguments a4)) =
      .cell [1, 2] [.text "custom", .text "single"] := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∃ p, decode a1 = .ok p ∧ p.floatingPoint = true ∧ p.pipelineCmultEn = true
    simp only [decode, decode_depth_eval a1 2 hd1, hf1, hp1, ht1, enabled_of_num_one, customFloat_of_num_one]
    exact ⟨_, rfl, rfl, rfl⟩
  · change decode a2 = .error (.control "floating_point")
    simp only [decode, decode_depth_eval a2 2 hd2, hf2, enabled_of_cell]
    rfl
  · change decode a3 = .error (.control "pipeline_cmult_en")
    simp only [decode, decode_depth_eval a3 2 hd3, hf3, hp3, enabled_of_text, enabled_of_cell]
    rfl
  · change decode a4 = .error (.control "float_type")
    simp only [decode, decode_depth_eval a4 2 hd4, hf4, hp4, ht4, enabled_of_num_one, enabled_of_text,
      customFloat_of_cell]
    rfl

/-- Separate-key `save_state` on floating-mode cache hit: editing a disabled
fixed-point parameter (`overflow`) in floating scalar mode hits `sameStateRaw`
(no redraw!) and persists the updated disabled parameter in `cache.parameters`. -/
theorem floating_hit_persists_disabled_params :
    let args1 : Pairs := [("floating_point", num 1), ("cmplx_a", .text "off"),
      ("cmplx_b", .text "off"), ("overflow", num 0)]
    let args2 : Pairs := [("floating_point", num 1), ("cmplx_a", .text "off"),
      ("cmplx_b", .text "off"), ("overflow", .numeric .uint8 [1, 1] [number 99])]
    let env : Environment :=
      { hash := fun _ => 7, library := false, maskType := "bus_mult",
        badEmpty := fun _ => false, parent := "top", hits := [], force := false }
    let key1 := drawingKey true false [] [] args1
    let key2 := drawingKey true false [] [] args2
    key1 = key2 ∧
    let saved1 := saveWithKey env.hash false key1 (arguments args1)
    sameStateRaw env.hash saved1 key2 = true ∧
    (saveWithKey env.hash false key2 (arguments args2)).parameters.lookup "overflow" =
      some (.numeric .uint8 [1, 1] [number 99]) := by
  have hk : drawingKey true false [] []
      [("floating_point", num 1), ("cmplx_a", .text "off"),
       ("cmplx_b", .text "off"), ("overflow", num 0)] =
      drawingKey true false [] []
      [("floating_point", num 1), ("cmplx_a", .text "off"),
       ("cmplx_b", .text "off"), ("overflow", .numeric .uint8 [1, 1] [number 99])] := rfl
  refine ⟨hk, ?_, rfl⟩
  dsimp only
  rw [← hk]
  exact saved_raw_hit _ _ _

end Mask

end Casper.BusMultFamily
