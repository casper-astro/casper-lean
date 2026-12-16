/- Arbitrary histories, latency, register state, event identity and productive witnesses. -/
import CasperLean.Blocks.Cmult4BitEmModel

namespace Casper.Blocks.Cmult4BitEm

open Casper.HW

def zeroWord (x : TV) : TV := ⟨x.ty, 0⟩

abbrev Samples := InputPort → Nat → TV

def totalInputs (x : Samples) : Inputs
  | 1, t => some (x .a t)
  | 2, t => some (x .b t)
  | 3, t => some (x .c t)
  | 4, t => some (x .d t)
  | _, _ => none

@[simp] theorem totalInputs_port (x : Samples) (p : InputPort) (t : Nat) :
    totalInputs x p.number t = some (x p t) := by cases p <;> rfl

def productAt (x : Samples) (p : Product) (t : Nat) : TV :=
  productWord (x p.left t) (x p.right t)

def componentAt (x : Samples) (imag : Bool) (t : Nat) : TV :=
  sumWord (!imag) (productAt x (sumLeft imag) t) (productAt x (sumRight imag) t)

theorem componentAt_real (x : Samples) (t : Nat) :
    componentAt x false t = realWord (x .a t) (x .b t) (x .c t) (x .d t) := rfl

theorem componentAt_imag (x : Samples) (t : Nat) :
    componentAt x true t = imagWord (x .a t) (x .b t) (x .c t) (x .d t) := rfl

def delayedWord (d : Nat) (x : Nat → TV) (t : Nat) : TV :=
  if d ≤ t then x (t-d) else zeroWord (x t)

theorem registered_total (d : Nat) (x : Nat → TV) (t : Nat) :
    registered d (fun s => some (x s)) t = some (delayedWord d x t) := by
  simp only [registered, delayedWord]
  split_ifs <;> rfl

theorem product_total (c : Config) (x : Samples) (p : Product) (t : Nat) :
    productSpec c (totalInputs x) p t =
      some (delayedWord c.multLatency (productAt x p) t) := by
  simp only [productSpec, totalInputs_port, pairWord, Option.pure_def]
  exact registered_total _ _ _

/-- Each of ac, ad, bc and bd is an embedded Mult driven by its two input
ports. At the end of the multiplier pipeline the actual graph delivers
their exact product, including the four-bit case in the block documentation. -/
theorem embedded_product_delivery (c : Config) (x : Samples) (p : Product) (s : Nat)
    (hl : Fitted (x p.left s)) (hr : Fitted (x p.right s)) :
    (circuit c).prim (.product p) = some (.mult c.multLatency false true false true) ∧
    (circuit c).driver (.product p) 1 = some (.input p.left, 1) ∧
    (circuit c).driver (.product p) 2 = some (.input p.right, 1) ∧
    ∃ y, (circuit c).eval (totalInputs x) 2 (s + c.multLatency) (.product p) 1 = some y ∧
      y.ty = productTy (x p.left s) (x p.right s) ∧
      y.val = (x p.left s).val * (x p.right s).val ∧
      ((x p.left s).ty.w = 4 → (x p.right s).ty.w = 4 → y.ty.w = 8) := by
  refine ⟨prim_product c p, driver_product_left c p, driver_product_right c p,
    productAt x p s, ?_, rfl, product_exact _ _ hl hr, ?_⟩
  · rw [eval_product c _ p 0, product_total]
    simp [delayedWord]
  · intro hw hw'
    simp [productAt, productWord, productTy, hw, hw']

/-- A fully explicit word-level specification for total inputs, without fixed-type assumptions. -/
theorem component_total (c : Config) (x : Samples) (imag : Bool) (t : Nat) :
    componentSpec c (totalInputs x) imag t =
      some (delayedWord c.addLatency (fun s =>
        sumWord (!imag) (delayedWord c.multLatency (productAt x (sumLeft imag)) s)
          (delayedWord c.multLatency (productAt x (sumRight imag)) s)) t) := by
  simp only [componentSpec, product_total, pairWord, Option.pure_def]
  exact registered_total _ _ _

def latency (c : Config) : Nat := c.multLatency + c.addLatency

/-- The contributing sample index, distinct from its possibly equal payload. -/
def origin (c : Config) (t : Nat) : Option Nat :=
  if latency c ≤ t then some (t-latency c) else none

theorem component_delivery (c : Config) (x : Samples) (imag : Bool) (t : Nat)
    (h : latency c ≤ t) :
    componentSpec c (totalInputs x) imag t = some (componentAt x imag (t-latency c)) := by
  have ha : c.addLatency ≤ t := by dsimp [latency] at h; omega
  have hm : c.multLatency ≤ t-c.addLatency := by dsimp [latency] at h; omega
  rw [component_total]
  simp only [delayedWord, ha, hm, ↓reduceIte, componentAt]
  congr 2 <;> congr 1 <;> dsimp [latency] <;> omega

/-- Every total input event reaches both public outputs at exactly the summed sample latency. -/
theorem delivery (c : Config) (x : Samples) (s : Nat) :
    execute c (totalInputs x) (s+latency c) =
      (some (realWord (x .a s) (x .b s) (x .c s) (x .d s)),
       some (imagWord (x .a s) (x .b s) (x .c s) (x .d s))) := by
  rw [complete_contract]
  simp only [specification, component_delivery c x false _ (Nat.le_add_left _ _),
    component_delivery c x true _ (Nat.le_add_left _ _), Nat.add_sub_cancel,
    componentAt_real, componentAt_imag]

/-- Ordinary multiplication at the public outputs, with independent binary
points aligned separately for the two components. Only sample s must fit. -/
theorem ordinary_delivery_exact (c : Config) (x : Samples) (s : Nat)
    (h : ∀ p, Fitted (x p s)) :
    ∃ r i, execute c (totalInputs x) (s + c.multLatency + c.addLatency) = (some r, some i) ∧
      r.val = realCode (x .a s) (x .b s) (x .c s) (x .d s) ∧
      i.val = imagCode (x .a s) (x .b s) (x .c s) (x .d s) ∧
      r.ty.bp = max ((x .a s).ty.bp + (x .c s).ty.bp) ((x .b s).ty.bp + (x .d s).ty.bp) ∧
      i.ty.bp = max ((x .b s).ty.bp + (x .c s).ty.bp) ((x .a s).ty.bp + (x .d s).ty.bp) := by
  have he := arithmetic_complete _ _ _ _ (h .a) (h .b) (h .c) (h .d)
  rw [Nat.add_assoc]
  exact ⟨_, _, delivery c x s, he.1, he.2.1, rfl, rfl⟩

/-- The corrected Summary and Description in Cmult_4bit_em.rst, in their
written operand order, for components sharing a binary point per factor. -/
theorem blockdoc_delivery (c : Config) (x : Samples) (s : Nat)
    (h : ∀ p, Fitted (x p s))
    (hab : (x .a s).ty.bp = (x .b s).ty.bp) (hcd : (x .c s).ty.bp = (x .d s).ty.bp) :
    ∃ r i, execute c (totalInputs x) (s + c.multLatency + c.addLatency) = (some r, some i) ∧
      r.val = (x .a s).val * (x .c s).val - (x .b s).val * (x .d s).val ∧
      i.val = (x .a s).val * (x .d s).val + (x .b s).val * (x .c s).val := by
  rw [Nat.add_assoc]
  exact ⟨_, _, delivery c x s, ordinary_product_formula _ _ _ _
    (h .a) (h .b) (h .c) (h .d) hab hcd⟩

/-- Exact end-to-end delivery for canonical `Fitted` unsigned complex inputs:
real output is signed `Fix_(wa+wc+1)_(bpa+bpc)` with value `ac - bd` (no wrap),
and imaginary output is unsigned `UFix_(wa+wc+1)_(bpa+bpc)` with value `bc + ad`. -/
theorem unsigned_delivery_exact (c : Config) (x : Samples) (s : Nat)
    (ha : Fitted (x .a s)) (hb : Fitted (x .b s)) (hc : Fitted (x .c s)) (hd : Fitted (x .d s))
    (hua : (x .a s).ty.arith = .unsigned) (huc : (x .c s).ty.arith = .unsigned)
    (hab : (x .a s).ty = (x .b s).ty) (hcd : (x .c s).ty = (x .d s).ty) :
    ∃ r i, execute c (totalInputs x) (s + latency c) = (some r, some i) ∧
      r.ty = { w := (x .a s).ty.w + (x .c s).ty.w + 1, arith := .signed,
               bp := (x .a s).ty.bp + (x .c s).ty.bp } ∧
      i.ty = { w := (x .a s).ty.w + (x .c s).ty.w + 1, arith := .unsigned,
               bp := (x .a s).ty.bp + (x .c s).ty.bp } ∧
      r.val = (x .a s).val * (x .c s).val - (x .b s).val * (x .d s).val ∧
      i.val = (x .b s).val * (x .c s).val + (x .a s).val * (x .d s).val := by
  have he := unsigned_complex_exact (x .a s) (x .b s) (x .c s) (x .d s) ha hb hc hd hua huc hab hcd
  exact ⟨_, _, delivery c x s, he.1, he.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩

theorem origin_iff (c : Config) (t s : Nat) :
    origin c t = some s ↔ t = s+latency c := by
  unfold origin
  split_ifs with h
  · simp only [Option.some.injEq]; omega
  · simp only [false_iff]; omega

theorem no_loss (c : Config) (s : Nat) : origin c (s+latency c) = some s := by
  exact (origin_iff c _ _).2 rfl

theorem no_duplication (c : Config) (t u s : Nat)
    (ht : origin c t = some s) (hu : origin c u = some s) : t = u := by
  exact ((origin_iff c t s).1 ht).trans ((origin_iff c u s).1 hu).symm

theorem no_reordering (c : Config) (t u s r : Nat)
    (ht : origin c t = some s) (hu : origin c u = some r) : t < u ↔ s < r := by
  rw [(origin_iff c t s).1 ht, (origin_iff c u r).1 hu]
  omega

/-- Event identity and word values are tied to the actual evaluator, even for equal payloads. -/
theorem event_contract (c : Config) (x : Samples) (t s : Nat)
    (h : origin c t = some s) :
    execute c (totalInputs x) t =
      (some (realWord (x .a s) (x .b s) (x .c s) (x .d s)),
       some (imagWord (x .a s) (x .b s) (x .c s) (x .d s))) ∧
    t = s+latency c := by
  have ht := (origin_iff c t s).1 h
  constructor
  · rw [ht]
    exact delivery c x s
  · exact ht

/-- Startup may infer its metadata from a current sample while emitting zero bits. -/
def metadataTime (c : Config) (t : Nat) : Nat :=
  if c.addLatency ≤ t then
    if c.multLatency ≤ t-c.addLatency then t-c.addLatency-c.multLatency else t-c.addLatency
  else if c.multLatency ≤ t then t-c.multLatency else t

theorem zero_sum (sub : Bool) (x y : TV) :
    sumWord sub (zeroWord x) (zeroWord y) = zeroWord (sumWord sub x y) :=
  sumWord_zero sub x y

theorem component_startup (c : Config) (x : Samples) (imag : Bool) (t : Nat)
    (h : t < latency c) :
    componentSpec c (totalInputs x) imag t =
      some (zeroWord (componentAt x imag (metadataTime c t))) := by
  rw [component_total]
  by_cases ha : c.addLatency ≤ t
  · have hm : ¬c.multLatency ≤ t-c.addLatency := by dsimp [latency] at h; omega
    simp [delayedWord, ha, hm, zero_sum, componentAt, metadataTime]
  · by_cases hm : c.multLatency ≤ t
    · simp [delayedWord, ha, hm, componentAt, metadataTime]
    · simp [delayedWord, ha, hm, componentAt, metadataTime, zeroWord]
      exact sumWord_type_congr _ _ _ _ _ rfl rfl

/-- Exact zero fill, independent of signedness, widths and time-varying metadata. -/
theorem startup (c : Config) (x : Samples) (t : Nat) (h : t < latency c) :
    execute c (totalInputs x) t =
      (some (zeroWord (realWord (x .a (metadataTime c t)) (x .b (metadataTime c t))
        (x .c (metadataTime c t)) (x .d (metadataTime c t)))),
       some (zeroWord (imagWord (x .a (metadataTime c t)) (x .b (metadataTime c t))
        (x .c (metadataTime c t)) (x .d (metadataTime c t))))) := by
  rw [complete_contract]
  simp only [specification, component_startup c x false t h,
    component_startup c x true t h, componentAt_real, componentAt_imag]

theorem combinational (x : Samples) (t : Nat) :
    execute ⟨0,0⟩ (totalInputs x) t =
      (some (realWord (x .a t) (x .b t) (x .c t) (x .d t)),
       some (imagWord (x .a t) (x .b t) (x .c t) (x .d t))) := by
  simpa [latency] using delivery ⟨0,0⟩ x t

/-- Causal congruence of an individual registered arithmetic stream. -/
theorem registered_prefix (d t : Nat) (x y : Nat → Option TV)
    (h : ∀ s, s ≤ t → x s = y s) : registered d x t = registered d y t := by
  unfold registered
  rw [h t (Nat.le_refl t)]
  cases y t with
  | none => rfl
  | some v =>
    split_ifs with hd
    · exact h (t-d) (Nat.sub_le t d)
    · rfl

theorem product_prefix (c : Config) (x y : Inputs) (p : Product) (t : Nat)
    (h : ∀ q : InputPort, ∀ s, s ≤ t → x q.number s = y q.number s) :
    productSpec c x p t = productSpec c y p t := by
  apply registered_prefix
  intro s hs
  rw [h p.left s hs, h p.right s hs]

theorem component_prefix (c : Config) (x y : Inputs) (imag : Bool) (t : Nat)
    (h : ∀ q : InputPort, ∀ s, s ≤ t → x q.number s = y q.number s) :
    componentSpec c x imag t = componentSpec c y imag t := by
  apply registered_prefix
  intro s hs
  have h' : ∀ q : InputPort, ∀ u, u ≤ s → x q.number u = y q.number u :=
    fun q u hu => h q u (Nat.le_trans hu hs)
  rw [product_prefix c x y (sumLeft imag) s h', product_prefix c x y (sumRight imag) s h']

/-- No future input or nonexistent control/sideband port can affect either output. -/
theorem causal_interface (c : Config) (x y : Inputs) (t : Nat)
    (h : ∀ q : InputPort, ∀ s, s ≤ t → x q.number s = y q.number s) :
    execute c x t = execute c y t := by
  rw [complete_contract, complete_contract]
  exact Prod.ext (component_prefix c x y false t h) (component_prefix c x y true t h)

/-- A history-register realization, with index 0 the most recently stored raw word. -/
def historyState (raw : Nat → Option TV) : Nat → Nat → Option TV
  | 0, _ => none
  | t+1, 0 => raw t
  | t+1, i+1 => historyState raw t i

theorem history_initial (raw : Nat → Option TV) (i : Nat) : historyState raw 0 i = none := rfl

theorem history_step (raw : Nat → Option TV) (t : Nat) :
    historyState raw (t+1) 0 = raw t ∧
    ∀ i, historyState raw (t+1) (i+1) = historyState raw t i := ⟨rfl, fun _ => rfl⟩

theorem history_closed (raw : Nat → Option TV) (t i : Nat) :
    historyState raw t i = if i < t then raw (t-(i+1)) else none := by
  induction t generalizing i with
  | zero => simp [historyState]
  | succ t ih =>
    cases i with
    | zero => simp [historyState]
    | succ i =>
      rw [historyState, ih]
      by_cases h : i < t
      · have h' : i+1 < t+1 := by omega
        simp only [h, h', ↓reduceIte]
        congr 1; omega
      · have h' : ¬i+1 < t+1 := by omega
        simp [h, h']

def finiteState (d : Nat) (raw : Nat → Option TV) (t : Nat) : List (Option TV) :=
  (List.range d).map (historyState raw t)

theorem finiteState_size (d : Nat) (raw : Nat → Option TV) (t : Nat) :
    (finiteState d raw t).length = d := by simp [finiteState]

/-- Every in-range finite-bank slot is the corresponding operational history register. -/
theorem finiteState_getD (d : Nat) (raw : Nat → Option TV) (t i : Nat) (hi : i < d) :
    (finiteState d raw t).getD i none = historyState raw t i := by
  simp only [finiteState, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]

/-- All stored slots initially contain absence; out-of-range reads also return absence.
Typed-zero fill belongs to the observation rule, not to an invented hardware valid bit. -/
theorem finiteState_initial (d : Nat) (raw : Nat → Option TV) (i : Nat) :
    (finiteState d raw 0).getD i none = none := by
  by_cases hi : i < d
  · simpa only [historyState] using finiteState_getD d raw 0 i hi
  · exact List.getD_eq_default _ _ (by
      simpa only [finiteState_size] using (Nat.le_of_not_gt hi))

/-- Each positive-size bank admits the current raw word, including absence, every sample. -/
theorem finiteState_shift_head (d : Nat) (raw : Nat → Option TV) (t : Nat) (hd : 0 < d) :
    (finiteState d raw (t+1)).getD 0 none = raw t := by
  simpa only [historyState] using finiteState_getD d raw (t+1) 0 hd

/-- Every remaining finite-bank slot shifts exactly one position per sample. -/
theorem finiteState_shift_tail (d : Nat) (raw : Nat → Option TV) (t i : Nat)
    (hi : i+1 < d) :
    (finiteState d raw (t+1)).getD (i+1) none = (finiteState d raw t).getD i none := by
  simp only [finiteState_getD d raw (t+1) (i+1) hi,
    finiteState_getD d raw t i (by omega), historyState]

/-- Exact operational observation of that register state, including zero latency and fill. -/
theorem register_state_contract (d : Nat) (raw : Nat → Option TV) (t : Nat) :
    registered d raw t =
      (raw t).bind (fun now =>
        if d = 0 then some now
        else if d ≤ t then historyState raw t (d-1) else some (zeroWord now)) := by
  cases h : raw t with
  | none => simp [registered, h]
  | some now =>
    by_cases hd : d = 0
    · simp [registered, h, hd]
    · by_cases ht : d ≤ t
      · have hi : d-1 < t := by omega
        simp [registered, h, hd, ht, history_closed, hi, show d-1+1 = d by omega]
      · simp [registered, h, hd, ht, zeroWord]

/-- A finite register bank's public observation. Current presence is the existing
interpreter convention; zero latency bypasses storage, and fill emits a typed zero. -/
def observeBank (d t : Nat) (now : Option TV) (bank : List (Option TV)) : Option TV :=
  now.bind fun value =>
    if d = 0 then some value
    else if d ≤ t then bank.getD (d-1) none else some (zeroWord value)

/-- The unbounded reference history can be replaced by exactly d stored slots. -/
theorem register_finite_state_contract (d : Nat) (raw : Nat → Option TV) (t : Nat) :
    registered d raw t = observeBank d t (raw t) (finiteState d raw t) := by
  by_cases hd : d = 0
  · simpa [observeBank, hd] using register_state_contract d raw t
  · have hi : d-1 < d := by omega
    simpa only [observeBank, finiteState_getD d raw t (d-1) hi] using
      register_state_contract d raw t

/-- Four independent multiplier register banks and two adder register banks. -/
def productState (c : Config) (inp : Inputs) (p : Product) (t : Nat) :=
  finiteState c.multLatency
    (fun s => pairWord productWord (inp p.left.number s) (inp p.right.number s)) t

def sumState (c : Config) (inp : Inputs) (imag : Bool) (t : Nat) :=
  finiteState c.addLatency (fun s => pairWord (sumWord (!imag))
    (productSpec c inp (sumLeft imag) s) (productSpec c inp (sumRight imag) s)) t

theorem circuit_state_shape (c : Config) (inp : Inputs) (t : Nat) :
    (∀ p, (productState c inp p t).length = c.multLatency) ∧
    (∀ imag, (sumState c inp imag t).length = c.addLatency) := by
  exact ⟨fun _ => finiteState_size _ _ _, fun _ => finiteState_size _ _ _⟩

/-- Every multiplier bank starts with absent history in each of its finite slots. -/
theorem product_state_initial (c : Config) (inp : Inputs) (p : Product) (i : Nat) :
    (productState c inp p 0).getD i none = none :=
  finiteState_initial _ _ _

/-- Both adder banks start with absent history in each of their finite slots. -/
theorem sum_state_initial (c : Config) (inp : Inputs) (imag : Bool) (i : Nat) :
    (sumState c inp imag 0).getD i none = none :=
  finiteState_initial _ _ _

/-- Complete finite multiplier-bank update, for arbitrary optional input histories. -/
theorem product_state_step (c : Config) (inp : Inputs) (p : Product) (t : Nat) :
    (0 < c.multLatency →
      (productState c inp p (t+1)).getD 0 none =
        pairWord productWord (inp p.left.number t) (inp p.right.number t)) ∧
    (∀ i, i+1 < c.multLatency →
      (productState c inp p (t+1)).getD (i+1) none =
        (productState c inp p t).getD i none) := by
  exact ⟨fun hd => finiteState_shift_head _ _ _ hd,
    fun i hi => finiteState_shift_tail _ _ _ i hi⟩

/-- Complete finite adder-bank update; its inputs are the proved multiplier streams. -/
theorem sum_state_step (c : Config) (inp : Inputs) (imag : Bool) (t : Nat) :
    (0 < c.addLatency →
      (sumState c inp imag (t+1)).getD 0 none =
        pairWord (sumWord (!imag)) (productSpec c inp (sumLeft imag) t)
          (productSpec c inp (sumRight imag) t)) ∧
    (∀ i, i+1 < c.addLatency →
      (sumState c inp imag (t+1)).getD (i+1) none =
        (sumState c inp imag t).getD i none) := by
  exact ⟨fun hd => finiteState_shift_head _ _ _ hd,
    fun i hi => finiteState_shift_tail _ _ _ i hi⟩

/-- Actual multiplier evaluation observes the final slot of its finite register bank. -/
theorem eval_product_state (c : Config) (inp : Inputs) (p : Product) (f t : Nat) :
    (circuit c).eval inp (f+2) t (.product p) 1 =
      observeBank c.multLatency t
        (pairWord productWord (inp p.left.number t) (inp p.right.number t))
        (productState c inp p t) := by
  rw [eval_product]
  exact register_finite_state_contract _ _ _

/-- Actual adder evaluation observes its finite bank, with actual evaluated child inputs. -/
theorem eval_sum_state (c : Config) (inp : Inputs) (imag : Bool) (f t : Nat) :
    (circuit c).eval inp (f+3) t (.sum imag) 1 =
      observeBank c.addLatency t
        (pairWord (sumWord (!imag))
          ((circuit c).eval inp (f+2) t (.product (sumLeft imag)) 1)
          ((circuit c).eval inp (f+2) t (.product (sumRight imag)) 1))
        (sumState c inp imag t) := by
  rw [eval_sum, eval_product, eval_product]
  exact register_finite_state_contract _ _ _

/-- Both public evaluator outputs are observations of the two finite output banks.
Their inputs are the independently specified, proved multiplier streams. -/
theorem execute_state (c : Config) (inp : Inputs) (t : Nat) :
    execute c inp t =
      (observeBank c.addLatency t
        (pairWord (sumWord true) (productSpec c inp .ac t) (productSpec c inp .bd t))
        (sumState c inp false t),
       observeBank c.addLatency t
        (pairWord (sumWord false) (productSpec c inp .bc t) (productSpec c inp .ad t))
        (sumState c inp true t)) := by
  rw [complete_contract]
  refine Prod.ext ?_ ?_ <;> dsimp only [specification, componentSpec] <;>
    exact register_finite_state_contract _ _ _

/-- Explicit input-side service premise: every data sample is present.
There is no hardware enable, reset, stall, or backpressure port. -/
theorem progress (c : Config) (x : Samples) (s : Nat) :
    ∃ r i, execute c (totalInputs x) (s+latency c) = (some r, some i) ∧
      origin c (s+latency c) = some s := by
  exact ⟨_, _, delivery c x s, no_loss c s⟩

theorem productive_configuration (m a : Nat) (x : Samples) (s : Nat) :
    resolve ⟨m,a⟩ = .ok ⟨m,a⟩ ∧
    ∃ r i, execute ⟨m,a⟩ (totalInputs x) (s+m+a) = (some r,some i) := by
  refine ⟨every_latency_pair m a, ?_⟩
  obtain ⟨r, i, h, _⟩ := progress ⟨m,a⟩ x s
  exact ⟨r,i,by simpa [latency, Nat.add_assoc] using h⟩

/-- Missing values at current inputs can mask an older event: this is model absence, not stall. -/
theorem registered_missing (d t : Nat) (raw : Nat → Option TV) (h : raw t = none) :
    registered d raw t = none := by simp [registered, h]

theorem no_input_no_output (c : Config) (t : Nat) :
    execute c (fun _ _ => none) t = (none,none) := by
  rw [complete_contract]
  simp [specification, componentSpec, productSpec, pairWord, registered]

/-- Longer prefixes extend the same unbounded execution by one sample. -/
theorem prefix_consistency (c : Config) (inp : Inputs) (n : Nat) :
    runPrefix c inp (n+1) = runPrefix c inp n ++ [execute c inp n] := by
  simp [runPrefix, List.range_succ]

def signedSamples : Samples
  | .a, _ => signedWord 4 0 1
  | .b, _ => signedWord 4 0 2
  | .c, _ => signedWord 4 0 3
  | .d, _ => signedWord 4 0 4

def unsignedSamples : Samples
  | .a, _ => unsignedWord 4 0 1
  | .b, _ => unsignedWord 4 0 2
  | .c, _ => unsignedWord 4 0 3
  | .d, _ => unsignedWord 4 0 4

/-- All four embedded products and both signed results for (1+2i)(3+4i).
The public outputs also distinguish the stale conjugating factor on the SLX mask. -/
theorem signed_execution_witness (c : Config) (s : Nat) :
    (∀ p : Product,
      (circuit c).prim (.product p) = some (.mult c.multLatency false true false true) ∧
      (circuit c).eval (totalInputs signedSamples) 2 (s + c.multLatency) (.product p) 1 =
        some (signedWord 8 0 (match p with | .ac => 3 | .ad => 4 | .bc => 6 | .bd => 8))) ∧
    ∃ r i, execute c (totalInputs signedSamples) (s+latency c) = (some r, some i) ∧
      r.val = -5 ∧ i.val = 10 ∧ r.val ≠ 1 * 3 + 2 * 4 ∧ i.val ≠ 2 * 3 - 1 * 4 := by
  constructor
  · intro p
    refine ⟨prim_product c p, ?_⟩
    rw [eval_product c _ p 0, product_total]
    simp only [delayedWord, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    cases p <;> rfl
  · refine ⟨_, _, delivery c signedSamples s, ?_⟩
    simp only [signedSamples]
    decide

/-- Unsigned 4-bit `(1, 2, 3, 4)` reaches the public evaluator as exact signed real
`-5` (`Fix_9_0`, no modular wrap) and unsigned imaginary `10` (`UFix_9_0`). -/
theorem unsigned_execution_witness (c : Config) (s : Nat) :
    ∃ r i, execute c (totalInputs unsignedSamples) (s+latency c) = (some r, some i) ∧
      r.ty = { w := 9, arith := .signed, bp := 0 } ∧ r.val = -5 ∧
      i.ty = { w := 9, arith := .unsigned, bp := 0 } ∧ i.val = 10 := by
  refine ⟨_, _, delivery c unsignedSamples s, ?_⟩
  exact unsigned_subtraction_witness

def missingCurrent : Inputs := fun p t =>
  if p = 1 ∧ t = 2 then none else totalInputs signedSamples p t

/-- A complete earlier event is suppressed by current absence; absence is not an enable port. -/
theorem missing_current_witness :
    execute ⟨1,1⟩ missingCurrent 2 = (none,none) ∧
    origin ⟨1,1⟩ 2 = some 0 ∧
    (∀ p : InputPort, missingCurrent p.number 0 = some (signedSamples p 0)) := by
  constructor
  · rw [complete_contract]
    decide
  · constructor
    · decide
    · intro p
      cases p <;> decide

/-- Zero fill and the first delivered event distinguish latency one from latency zero. -/
theorem default_latency_witness :
    execute ⟨1,0⟩ (totalInputs signedSamples) 0 =
      (some (signedWord 9 0 0), some (signedWord 9 0 0)) ∧
    execute ⟨1,0⟩ (totalInputs signedSamples) 1 =
      (some (signedWord 9 0 (-5)), some (signedWord 9 0 10)) := by
  constructor <;> rw [complete_contract] <;> decide

/-- Under default latencies `(1, 0)`, unsigned inputs fill `(Fix_9_0(0), UFix_9_0(0))` at
`t = 0` and deliver `(Fix_9_0(-5), UFix_9_0(10))` at `t = 1`. -/
theorem unsigned_default_latency_witness :
    execute ⟨1,0⟩ (totalInputs unsignedSamples) 0 =
      (some (signedWord 9 0 0), some (unsignedWord 9 0 0)) ∧
    execute ⟨1,0⟩ (totalInputs unsignedSamples) 1 =
      (some (signedWord 9 0 (-5)), some (unsignedWord 9 0 10)) := by
  constructor <;> rw [complete_contract] <;> decide

/-- Legal productive histories exist for every choice of four positive-width formats,
including arbitrary independent integer binary points and signedness. -/
theorem productive_formats (c : Config) (types : InputPort → Ty)
    (hw : ∀ p, 0 < (types p).w) (hb : ∀ p, (types p).bool = false) :
    ∃ x : Samples, (∀ p t, (x p t).ty = types p ∧ Fitted (x p t)) ∧
      ∀ s, ∃ r i, execute c (totalInputs x) (s + latency c) = (some r, some i) ∧
        origin c (s + latency c) = some s := by
  refine ⟨fun p _ => ⟨types p, 0⟩, ?_, ?_⟩
  · intro p t
    exact ⟨rfl, fitted_zero (types p) (hw p) (hb p)⟩
  · intro s
    exact progress c (fun p _ => ⟨types p, 0⟩) s

end Casper.Blocks.Cmult4BitEm
