import CasperLean.Blocks.PowerFamilyOptional

/-!
Complete canonical-word contract for the pinned static power drawing.
The closed arithmetic specification below never invokes the drawing, its runner,
its primitive arithmetic, or the implementation-shaped powerOutput function.
The optional contract imported above covers all other represented input arrays.
-/
namespace Casper.Blocks.PowerFamily
open Casper.HW Casper.Fixed

/-- Explicit signed raw parameters: negative inputs are not silently truncated. -/
structure ResolvedConfig where
  bitWidth : ℤ := 18
  addLatency : ℤ := 2
  multLatency : ℤ := 3
  deriving Repr, DecidableEq

/-- These are Lean adapter diagnostics, not claims about vendor error wording. -/
inductive ConfigError
  | negativeWidth | zeroWidth | negativeAddLatency | negativeMultLatency
  deriving Repr, DecidableEq

/-- Upstream `system_107.xml` sets the `c_to_ri` child's `bin_pt` to
`BitWidth-1`, which is `-1` at width zero; the historical drawing's natural
subtraction would instead compute `0`. Width zero is therefore rejected. -/
def resolve (p : ResolvedConfig) : Except ConfigError PowerP :=
  if p.bitWidth < 0 then .error .negativeWidth
  else if p.bitWidth = 0 then .error .zeroWidth
  else if p.addLatency < 0 then .error .negativeAddLatency
  else if p.multLatency < 0 then .error .negativeMultLatency
  else .ok ⟨p.bitWidth.toNat, p.addLatency.toNat, p.multLatency.toNat⟩

def checked (p : ResolvedConfig) : Except ConfigError (Netlist PowerV) :=
  (resolve p).map powerDrawing

/-- Exhaustive integer parameter partition, including diagnostic priority. -/
theorem configuration_coverage (p : ResolvedConfig) :
    (p.bitWidth < 0 ∧ resolve p = .error .negativeWidth) ∨
    (p.bitWidth = 0 ∧ resolve p = .error .zeroWidth) ∨
    (0 < p.bitWidth ∧ p.addLatency < 0 ∧ resolve p = .error .negativeAddLatency) ∨
    (0 < p.bitWidth ∧ 0 ≤ p.addLatency ∧ p.multLatency < 0 ∧
      resolve p = .error .negativeMultLatency) ∨
    (0 < p.bitWidth ∧ 0 ≤ p.addLatency ∧ 0 ≤ p.multLatency ∧
      resolve p = .ok ⟨p.bitWidth.toNat, p.addLatency.toNat, p.multLatency.toNat⟩) := by
  by_cases hw : p.bitWidth < 0
  · exact Or.inl ⟨hw, by simp [resolve, hw]⟩
  · by_cases hz : p.bitWidth = 0
    · exact Or.inr (Or.inl ⟨hz, by simp [resolve, hz]⟩)
    · by_cases ha : p.addLatency < 0
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, ha, by simp [resolve, hw, hz, ha]⟩))
      · by_cases hm : p.multLatency < 0
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hm,
            by simp [resolve, hw, hz, ha, hm]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega,
            by simp [resolve, hw, hz, ha, hm]⟩)))

theorem resolve_natural (p : PowerP) (hw : 0 < p.bitWidth) :
    resolve ⟨p.bitWidth, p.addLatency, p.multLatency⟩ = .ok p := by
  obtain ⟨w, a, m⟩ := p
  have hn : ¬ ((w : ℤ) < 0) := by omega
  have hz : ¬ w = 0 := Nat.pos_iff_ne_zero.mp hw
  have ha : ¬ ((a : ℤ) < 0) := by omega
  have hm : ¬ ((m : ℤ) < 0) := by omega
  simp [resolve, hn, hz, ha, hm]

/-- Every accepted configuration has positive width, so the drawing's natural
`w-1` child binary point equals the upstream integer `BitWidth-1`. -/
theorem resolve_positive_width (p : ResolvedConfig) (q : PowerP)
    (h : resolve p = .ok q) :
    0 < q.bitWidth ∧ ((q.bitWidth - 1 : ℕ) : ℤ) = (q.bitWidth : ℤ) - 1 := by
  unfold resolve at h
  split_ifs at h with h1 h2 h3 h4
  cases h
  show 0 < p.bitWidth.toNat ∧
    ((p.bitWidth.toNat - 1 : ℕ) : ℤ) = (p.bitWidth.toNat : ℤ) - 1
  have hpos : 0 < p.bitWidth.toNat := by omega
  exact ⟨hpos, by omega⟩

/-- Width zero is rejected by both `resolve` and `checked`, before any
drawing with a mistranscribed `bin_pt` is constructed. -/
theorem zero_width_rejected_witness :
    resolve ⟨0, 2, 3⟩ = .error .zeroWidth ∧
    checked ⟨0, 2, 3⟩ = .error .zeroWidth ∧
    resolve ⟨0, -1, -1⟩ = .error .zeroWidth := ⟨rfl, rfl, rfl⟩

theorem mask_defaults : resolve {} = .ok (⟨18, 2, 3⟩ : PowerP) := rfl

theorem negative_priority_witness :
    resolve ⟨-1, -1, -1⟩ = .error .negativeWidth ∧
    resolve ⟨1, -1, -1⟩ = .error .negativeAddLatency ∧
    resolve ⟨1, 0, -1⟩ = .error .negativeMultLatency := ⟨rfl, rfl, rfl⟩

def resultTy (p : PowerP) : Ty :=
  {w := 2*p.bitWidth+1, bp := 2*(p.bitWidth : ℤ)}

def latency (p : PowerP) : ℕ := p.multLatency + p.addLatency

def signedReal (w x : ℕ) : ℤ := ofBits true w (x / 2^w % 2^w)
def signedImag (w x : ℕ) : ℤ := ofBits true w (x % 2^w)

/-- Closed integer contract, including the stock source's unsigned wrap. -/
def modularPower (w x : ℕ) : ℤ :=
  (4 * (signedReal w x * signedReal w x + signedImag w x * signedImag w x)) %
    (2 : ℤ)^(2*w+1)

def canonicalValue (p : PowerP) (x : ℕ → ℕ) (t : ℕ) : ℤ :=
  if latency p ≤ t then modularPower p.bitWidth (x (t-latency p)) else 0

def canonicalWord (p : PowerP) (x : ℕ → ℕ) (t : ℕ) : TV :=
  ⟨resultTy p, (canonicalValue p x t).toNat⟩

/-- All raw packed integers are admitted; high noncanonical bits are sliced away. -/
def canonicalInput (p : PowerP) (x : ℕ → ℕ) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (fun t => some ⟨{w := 2*p.bitWidth}, x t⟩)]

theorem canonicalInput_sample (p : PowerP) (x : ℕ → ℕ) (T t : ℕ) (ht : t ≤ T) :
    ((canonicalInput p x T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := 2*p.bitWidth}, x t⟩ := by
  simp [canonicalInput, show t < T+1 by omega]

theorem zero_width_instant (x : ℕ) :
    powerInstant 0 x = (⟨{w := 1, bp := 0}, 0⟩ : TV) := by
  simp [powerInstant, powerSum, powerReal, powerImag, powerSquareTy,
    powerSquareBits, addSubValue, addSubExact, TV.val, ofBits, requant, fit, toBits]

theorem modularPower_zero_width (x : ℕ) : modularPower 0 x = 0 := by
  simp [modularPower, signedReal, signedImag, ofBits]

/-- The old implementation-shaped output equals the independent closed value. -/
theorem output_value (p : PowerP) (x : ℕ → ℕ) (t : ℕ) :
    (powerOutput p x t).val = canonicalValue p x t := by
  by_cases ht : latency p ≤ t
  · have hs : t-p.addLatency-p.multLatency = t-latency p := by
      simp [latency, Nat.sub_sub, Nat.add_comm]
    by_cases hw : p.bitWidth = 0
    · rw [powerOutput_after p x t ht]
      simp [hw, zero_width_instant, canonicalValue, ht, modularPower_zero_width,
        TV.val, ofBits]
    · have h := powerOutput_decoded_mod p (by omega) x t ht
      simpa [canonicalValue, ht, modularPower, signedReal, signedImag,
        powerReal, powerImag, hs] using h
  · rw [powerOutput_startup p x t (by simpa [latency] using Nat.lt_of_not_ge ht)]
    simp [canonicalValue, ht, TV.val, ofBits]

theorem output_word (p : PowerP) (x : ℕ → ℕ) (t : ℕ) :
    powerOutput p x t = canonicalWord p x t := by
  have hv := output_value p x t
  have hb : ((powerOutput p x t).bits : ℤ) = canonicalValue p x t := by
    simpa [TV.val, powerOutput, ofBits] using hv
  have hn : (powerOutput p x t).bits = (canonicalValue p x t).toNat := by
    exact_mod_cast congrArg Int.toNat hb
  change (⟨resultTy p, (powerOutput p x t).bits⟩ : TV) = _
  rw [hn]
  rfl

/-- Actual optimized runner, arbitrary finite horizon and arbitrary canonical
input history; there is no output-side assumption or fixed-trace restriction. -/
theorem run_canonical_contract (p : PowerP) (ins : Array (Array (Option TV)))
    (x : ℕ → ℕ) (T t : ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none =
      some ⟨{w := 2*p.bitWidth}, x s⟩) :
    (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none =
      some (canonicalWord p x t) := by
  have h := power_sem_value p 0 T t ins x ht hx
  simpa only [Netlist.sem, output_word] using h

/-- A productive, explicit input prefix exists for every natural configuration
and every data history, including width/latency zero. -/
theorem productive_history (p : PowerP) (x : ℕ → ℕ) (T t : ℕ) (ht : t ≤ T) :
    (((powerDrawing p).run (canonicalInput p x T) T)[0]?.bind (·[t]?)).getD none =
      some (canonicalWord p x t) :=
  run_canonical_contract p _ x T t ht (canonicalInput_sample p x T)

/-- CASPER-396. For the documented packed port, the actual output carries
UFix_(2B+1)_(2B) throughout startup and steady state. Neither the input flags
nor future samples enter the contract. M and A vary independently. -/
theorem canonical_metadata (p : PowerP) (x : ℕ → ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ t, ∃ v : TV, inputAt ins s = some v ∧
      v.ty.w = 2*p.bitWidth ∧ v.bits = x s) :
    let ty : Ty := {w := 2*p.bitWidth+1, bp := 2*(p.bitWidth : ℤ),
                    arith := .unsigned, bool := false}
    let L := p.multLatency + p.addLatency
    (canonicalWord p x t).ty = ty ∧ latency p = L ∧
    (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty, if L ≤ t then (modularPower p.bitWidth (x (t-L))).toNat else 0⟩ := by
  refine ⟨rfl,rfl,?_⟩
  rw [packed_prefix p ins (canonicalInput p x T) T t ht, productive_history p x T t ht]
  · by_cases h : p.multLatency + p.addLatency ≤ t <;>
      simp [canonicalWord, canonicalValue, resultTy, latency, h]
  · intro s hs
    obtain ⟨v,hv,hw,hb⟩ := hx s hs
    exact ⟨v,_,hv,canonicalInput_sample p x T s (le_trans hs ht),hw,hb⟩

theorem canonical_decoded (p : PowerP) (x : ℕ → ℕ) (t : ℕ) :
    (canonicalWord p x t).val = canonicalValue p x t := by
  rw [← output_word]
  exact output_value p x t

theorem canonical_bounded (p : PowerP) (x : ℕ → ℕ) (t : ℕ) :
    0 ≤ canonicalValue p x t ∧
    canonicalValue p x t < (2 : ℤ)^(2*p.bitWidth+1) := by
  have hp : 0 < (2 : ℤ)^(2*p.bitWidth+1) := by positivity
  by_cases ht : latency p ≤ t
  · simp only [canonicalValue, ht, ↓reduceIte, modularPower]
    exact ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
  · simp [canonicalValue, ht, hp]

theorem canonical_fitted (p : PowerP) (x : ℕ → ℕ) (t : ℕ) :
    (canonicalWord p x t).bits < 2^(2*p.bitWidth+1) := by
  have h := canonical_bounded p x t
  have hi : ((canonicalValue p x t).toNat : ℤ) < (2 : ℤ)^(2*p.bitWidth+1) := by
    simpa [Int.toNat_of_nonneg h.1] using h.2
  exact_mod_cast hi

/-- Source input clock is explicit and independent of payload equality. -/
def eventOrigin (p : PowerP) (t : ℕ) : Option ℕ :=
  if latency p ≤ t then some (t-latency p) else none

def deliveryClock (p : PowerP) (s : ℕ) : ℕ := s + latency p

theorem event_origin_iff (p : PowerP) (t s : ℕ) :
    eventOrigin p t = some s ↔ t = deliveryClock p s := by
  simp only [eventOrigin, deliveryClock]
  split_ifs with h <;> simp_all <;> omega

theorem event_no_loss (p : PowerP) (s : ℕ) :
    eventOrigin p (deliveryClock p s) = some s :=
  (event_origin_iff p _ s).2 rfl

theorem event_no_duplication (p : PowerP) (t u s : ℕ)
    (ht : eventOrigin p t = some s) (hu : eventOrigin p u = some s) : t = u := by
  rw [event_origin_iff] at ht hu
  exact ht.trans hu.symm

theorem event_order (p : PowerP) (s u : ℕ) :
    deliveryClock p s < deliveryClock p u ↔ s < u := by
  simp [deliveryClock]

theorem canonical_startup (p : PowerP) (x : ℕ → ℕ) (t : ℕ) (ht : t < latency p) :
    canonicalWord p x t = ⟨resultTy p, 0⟩ ∧ eventOrigin p t = none := by
  simp [canonicalWord, canonicalValue, eventOrigin, show ¬latency p ≤ t by omega]

/-- At every input clock s, exactly its value is delivered at s+M+A. -/
theorem delivery (p : PowerP) (x : ℕ → ℕ) (s : ℕ) :
    (((powerDrawing p).run (canonicalInput p x (deliveryClock p s))
      (deliveryClock p s))[0]?.bind (·[deliveryClock p s]?)).getD none =
      some ⟨resultTy p, (modularPower p.bitWidth (x s)).toNat⟩ ∧
    eventOrigin p (deliveryClock p s) = some s := by
  refine ⟨?_, event_no_loss p s⟩
  rw [productive_history p x _ _ (le_refl _)]
  simp [canonicalWord, canonicalValue, deliveryClock]

/-- Useful unbounded operation: arbitrary finite prefixes agree on every
shared observation. No global finite runtime bound is assumed. -/
theorem canonical_prefix_consistent (p : PowerP) (x : ℕ → ℕ) (T U t : ℕ)
    (ht : t ≤ T) (hu : t ≤ U) :
    (((powerDrawing p).run (canonicalInput p x T) T)[0]?.bind (·[t]?)).getD none =
    (((powerDrawing p).run (canonicalInput p x U) U)[0]?.bind (·[t]?)).getD none := by
  rw [productive_history p x T t ht, productive_history p x U t hu]

theorem canonical_input_causality (p : PowerP) (x y : ℕ → ℕ) (t : ℕ)
    (h : ∀ s ≤ t, x s = y s) : canonicalWord p x t = canonicalWord p y t := by
  unfold canonicalWord canonicalValue
  split_ifs with ht
  · rw [h (t-latency p) (Nat.sub_le _ _)]
  · rfl

/-- The recursive evaluator agrees with the independent contract on the
precisely stated canonical domain and fuel; no global run/eval equality. -/
theorem eval_canonical_contract (p : PowerP) (inp : ℕ → ℕ → Option TV)
    (x : ℕ → ℕ) (f t : ℕ) (hf : 5 ≤ f)
    (hx : ∀ s, inp 1 s = some ⟨{w := 2*p.bitWidth}, x s⟩) :
    (powerDrawing p).eval inp f t .power 1 = some (canonicalWord p x t) := by
  rw [power_eval p inp x hx f t hf, output_word]

/-- Exhaustive top-level interface, source node count, and primitive kinds. -/
theorem interface (p : PowerP) :
    (powerDrawing p).blocks.length = 6 ∧ (powerDrawing p).wires.length = 8 ∧
    (powerDrawing p).blocks =
      [(.c, .inport 1), (.split, powerSplit p.bitWidth),
       (.realSquare, .mult p.multLatency false true),
       (.imagSquare, .mult p.multLatency false true),
       (.adder, .addSub false .unsigned (2*p.bitWidth+1) (2*(p.bitWidth : ℤ))
          .truncate .wrap p.addLatency), (.power, .outport 1)] :=
  ⟨rfl, rfl, rfl⟩

theorem exact_wiring (p : PowerP) :
    (powerDrawing p).wires =
      [⟨.c,1,.split,1⟩,⟨.split,1,.realSquare,1⟩,⟨.split,1,.realSquare,2⟩,
       ⟨.split,2,.imagSquare,1⟩,⟨.split,2,.imagSquare,2⟩,
       ⟨.realSquare,1,.adder,1⟩,⟨.imagSquare,1,.adder,2⟩,⟨.adder,1,.power,1⟩] := rfl

/-- Names, library reference, evaluated parameters, arity and the actual
embedded runner of the unique CASPER child in the stored parent. -/
theorem parent_binding (p : PowerP) :
    let g := powerDrawing p
    let w := p.bitWidth
    g.blocks.map (fun b => g.name b.1) =
      ["c","c_to_ri","real_square","imag_square","power_adder","power"] ∧
    g.blocks.map (fun b => b.2.kind) =
      ["Inport","casper_library_misc/c_to_ri","xbsIndex_r4/Mult",
       "xbsIndex_r4/Mult","xbsIndex_r4/AddSub","Outport"] ∧
    g.prim .split = some (.lib "casper_library_misc/c_to_ri"
      [("n_bits",toString w),("bin_pt",toString (w-1))] 1 2
      (Netlist.sem 64 (.ok (cToRi w (w-1))))) := ⟨rfl,rfl,rfl⟩

/-- Complete referenced SID 4, including MSB/LSB alignment, forced signed
reinterpretation, and the distinct real and imaginary output ports. -/
theorem child_graph (w : ℕ) (hw : 0 < w) :
    let g := cToRi w (w-1)
    g.blocks.map (fun b => g.name b.1) =
      ["c","slice_re","slice_im","force_re","force_im","re","im"] ∧
    g.blocks.map (fun b => b.2.kind) =
      ["Inport","xbsIndex_r4/Slice","xbsIndex_r4/Slice","xbsIndex_r4/Reinterpret",
       "xbsIndex_r4/Reinterpret","Outport","Outport"] ∧
    g.blocks = [(.c,.inport 1),(.sliceRe,.sliceU w 0 false),
      (.sliceIm,.sliceL w 0 false false),
      (.forceRe,.reinterpret .signed ((w : ℤ)-1)),
      (.forceIm,.reinterpret .signed ((w : ℤ)-1)),(.re,.outport 1),(.im,.outport 2)] ∧
    g.wires = [⟨.c,1,.sliceRe,1⟩,⟨.c,1,.sliceIm,1⟩,
      ⟨.sliceRe,1,.forceRe,1⟩,⟨.sliceIm,1,.forceIm,1⟩,
      ⟨.forceRe,1,.re,1⟩,⟨.forceIm,1,.im,1⟩] := by
  refine ⟨rfl,rfl,?_,rfl⟩
  rw [show (w : ℤ)-1 = ((w-1 : ℕ) : ℤ) by omega]
  rfl

/-- The documented defaults are the defaults of both adapters and of the
actual graph. The two parallel multiplier stages contribute only once. -/
theorem documented_defaults :
    ({} : ResolvedConfig) = ⟨18,2,3⟩ ∧ ({} : PowerP) = ⟨18,2,3⟩ ∧
    checked {} = .ok (powerDrawing ⟨18,2,3⟩) ∧
    ((powerDrawing {}).prim .realSquare).map Prim.latency = some 3 ∧
    ((powerDrawing {}).prim .imagSquare).map Prim.latency = some 3 ∧
    ((powerDrawing {}).prim .adder).map Prim.latency = some 2 ∧
    latency {} = 5 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Every positive width and pair of natural delays yields the advertised
stages and exact clock mapping through the checked entry point. -/
theorem documented_pipeline (B A M s t : ℕ) (hB : 0 < B) :
    let p : PowerP := ⟨B,A,M⟩
    let g := powerDrawing p
    checked ⟨B,A,M⟩ = .ok g ∧
    (g.prim .realSquare).map Prim.latency = some M ∧
    (g.prim .imagSquare).map Prim.latency = some M ∧
    g.prim .adder = some (.addSub false .unsigned (2*B+1) (2*(B : ℤ)) .truncate .wrap A) ∧
    (g.prim .adder).map Prim.latency = some A ∧
    (eventOrigin p t = some s ↔ t = s + (M + A)) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,event_origin_iff _ t s⟩
  unfold checked
  rw [resolve_natural ⟨B,A,M⟩ hB]
  rfl

theorem source_child_binary_point (w : ℕ) (hw : 0 < w) :
    ((w-1 : ℕ) : ℤ) = (w : ℤ)-1 := by omega

/-- Preserve the source/model boundary at zero, rather than silently claiming
that natural subtraction transcribes the raw source integer expression. -/
theorem zero_width_binary_point_boundary :
    (((0:ℕ)-1 : ℕ) : ℤ) ≠ (0:ℤ)-1 := by decide

theorem wrap_counterexample :
    signedReal 1 3 = -1 ∧ signedImag 1 3 = -1 ∧
    modularPower 1 3 = 0 ∧
    4*(signedReal 1 3*signedReal 1 3 + signedImag 1 3*signedImag 1 3) = 8 := by
  decide

theorem signed_distinguishing_witness :
    signedReal 2 13 = -1 ∧ signedImag 2 13 = 1 ∧ modularPower 2 13 = 8 := by
  decide

theorem zero_latency_witness :
    canonicalWord ⟨2,0,0⟩ (fun _ => 1) 0 = ⟨{w := 5, bp := 4},4⟩ := by
  decide

theorem latency_distinguishing_witness :
    canonicalWord ⟨2,1,2⟩ (fun _ => 1) 2 = ⟨{w := 5, bp := 4},0⟩ ∧
    canonicalWord ⟨2,1,2⟩ (fun _ => 1) 3 = ⟨{w := 5, bp := 4},4⟩ := by
  decide

theorem equal_payload_distinct_events (p : PowerP) (s : ℕ) :
    eventOrigin p (deliveryClock p s) = some s ∧
    eventOrigin p (deliveryClock p (s+1)) = some (s+1) ∧
    deliveryClock p s < deliveryClock p (s+1) := by
  exact ⟨event_no_loss p s, event_no_loss p (s+1), (event_order p s (s+1)).2 (by omega)⟩

end Casper.Blocks.PowerFamily
