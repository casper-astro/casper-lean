import CasperLean.Candidates

namespace CasperLean.Tap.PublicClient

example : resolve defaultExampleRaw = .ready defaultExample := default_resolves

example (c : Config) : compileGraph (sourceGraph c.raw) = some c := compile_source c

/-- A client obtains all public-output clauses without assuming child correctness. -/
example (c : Config) (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    PublicContract c types input t (runCircuit c types input t) :=
  complete_contract c types input t

/-- The checked source graph produces an output satisfying the public contract. -/
example (c : Config) (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    ∃ out, executeGraph c (sourceGraph c.raw) types input t = some out ∧
      PublicContract c types input t out :=
  execute_source_contract c types input t

/-- Data delivery is unconditional, even for arbitrary retriggering sync histories. -/
example (c : Config) (types : InputMetadata) (input : Nat → Input c) (n : Nat) :
    (runCircuit c types input (n + c.delay)).dout.bits = (input n).din ∧
      (runCircuit c types input (n + c.delay)).dataEvent = some n :=
  data_delivery c types input n

/-- A sufficiently separated trigger marks the correctly delayed data event. -/
example (c : Config) (types : InputMetadata) (input : Nat → Input c) (n : Nat)
    (htrigger : (input n).sync = true)
    (hquiet : ∀ k, n < k → k < n + c.delay → (input k).sync = false) :
    (runCircuit c types input (n + c.delay)).syncOut = true ∧
      (runCircuit c types input (n + c.delay)).dout.bits = (input n).din := by
  exact ⟨(Sync.isolated_delivery c.delay (fun k => (input k).sync) n htrigger hquiet).2,
    (data_delivery c types input n).1⟩

/-- Public source geometry can be used without supplying a memory-size assumption. -/
example (c : Config) :
    c.capacity ≤ Geometry.ramDepth c.delay ∧
      c.capacity - 1 < Geometry.ramDepth c.delay ∧
      c.delay < 2 ^ Geometry.syncWidth c.delay :=
  Geometry.source_config_geometry c

/-- The full source-depth RAM, including readout registers, preserves event identity. -/
example {α : Type} (p : Memory.Params) (input : Nat → α) (t : Nat) :
    Geometry.fullObserve (Geometry.fullStates p (Geometry.source_depth_fits p) input t) =
      if Memory.delay p ≤ t then
        some (t - Memory.delay p, input (t - Memory.delay p)) else none :=
  Geometry.source_ram_contract p input t

/-- Clock histories cannot overflow the source's resolved unsigned sync-counter width. -/
example (c : Config) (sync : Nat → Bool) (t : Nat) :
    (BitVec.ofNat (Geometry.syncWidth c.delay) (Sync.count c.delay sync t)).toNat =
      Sync.count c.delay sync t :=
  Geometry.sync_counter_word_exact c.delay _ (Sync.count_bound c.delay sync t)

/-- The source counter's address is represented exactly at its resolved word width. -/
example {α : Type} (p : Memory.Params) (input : Nat → α) (t : Nat) :
    (BitVec.ofNat (Geometry.ramWidth (Memory.delay p))
      (Memory.ringStates p input t).address.val).toNat =
        (Memory.ringStates p input t).address.val :=
  Geometry.source_address_word_exact p input t

/-- Power-of-two RAM cells outside the visited ring retain initial zero provenance. -/
example {α : Type} (p : Memory.Params) (input : Nat → α) (t : Nat)
    (i : Fin (Geometry.ramDepth (Memory.delay p))) (hi : p.capacity ≤ i.val) :
    (Geometry.fullStates p (Geometry.source_depth_fits p) input t).ram.cells i = none :=
  Geometry.source_unused_cells_zero p input t i hi

/-- Default mask timings expose three distinct input clocks at output clock four. -/
example (types : InputMetadata) (input : Nat → Input defaultExample) :
    (runCircuit defaultExample types input 4).dataEvent = some 0 ∧
      (runCircuit defaultExample types input 4).productEvent = some 2 ∧
      (runCircuit defaultExample types input 4).coeffEvent = 4 ∧
      (runCircuit defaultExample types input 4).tapsEvent = 4 := by
  exact ⟨(data_event_iff defaultExample types input 4 0).mpr (by decide),
    (product_event_iff defaultExample types input 4 2).mpr (by decide), rfl, rfl⟩

/-- Useful signed arithmetic and an aligned sync pulse exist for every legal configuration. -/
example (c : Config) (types : InputMetadata) :
    ∃ input : Nat → Input c,
      ((runCircuit c types input c.multLatency).tapsOut.bits.extractLsb'
        (c.tapsWidth + c.productWidth) c.productWidth).toInt = 1 ∧
      (runCircuit c types input c.delay).syncOut = true := by
  obtain ⟨input, hreal, _, _, hsync⟩ := productive_witness c types
  exact ⟨input, hreal, hsync⟩

/-- The compiled bypass remains operational even with unused negative B. -/
example (r : RawConfig) (hz : r.delay = 0) (hp : r.Primitives) :
    wellRouted (sourceGraph r) = true ∧
    compileGraph (sourceGraph r) = some (bypassConfig r hz hp) :=
  ⟨(zero_delay_routing r hz).2.1, compile_zero r hz hp⟩

example (c : Config) (hz : c.delay = 0) (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    ∃ out, executeGraph c (sourceGraph c.raw) types input t = some out ∧
      out.dout.bits = (input t).din ∧ out.dataEvent = some t ∧ out.syncOut = (input t).sync ∧
      out.syncEvent = (if (input t).sync then some t else none) ∧ PublicContract c types input t out :=
  zero_delay_execution c hz types input t

example (c : Config) (hz : c.delay = 0) (input : Nat → Input c) (t : Nat) :
    (stateAfter c input t).counter = 0 := (zero_delay_state c hz input t).2.1

example (g : Graph) (h : g.raw.delay = 12) (b : g.raw.bramLatency = 11) :
    compileGraph g = none := by
  apply compile_source_error g (.shortRing
    "delay_bram_init: delay value (12) must exceed BRAM latency (11) by at least two clocks.")
  rw [h,b]
  exact short_ring_diagnostic 12 11 (by decide) (by decide) (by decide) (by decide) (by decide)

example (g : Graph) (h : g.wires ≠ sourceWires) : compileGraph g = none :=
  compile_rejects_drift g (.inr (.inl h))

example (g : Graph) (bad : g.settings ≠ sourceSettings ++ parentExtras) : compileGraph g = none :=
  compile_rejects_drift g (.inr (.inr (.inl bad)))

example (g : Graph) (bad : g.children ≠ childInventory g.raw) : compileGraph g = none :=
  compile_rejects_drift g (.inr (.inr (.inr (.inr (.inl bad)))))

example (g : Graph) (i : Nat) (actual target : Child) (ha : g.children[i]? = some actual)
    (ht : (childInventory g.raw)[i]? = some target) (bad : actual.settings ≠ target.settings) :
    compileGraph g = none :=
  compile_rejects_child g i actual target ha ht (.inr (.inr (.inr bad)))

example (r : RawConfig) (hz : r.delay = 0) :
    (sourceGraph r).children = [splitChild,bypassChild,packChild,syncChild] :=
  (zero_delay_routing r hz).2.2.2.2.2.1

example (d : Nat) :
    (ramChild d).wires = [("counter",1,"ram",1),("din",1,"ram",2),("constant",1,"ram",3),
      ("ram",1,"dout",1)] := by rw [ramChild_exact]

open Mask

example (cls : String) (v : Int) :
    integerValue (scalar cls v) = some v ↔
      cls ∈ ["double","single","int8","uint8","int16","uint16","int32","uint32","int64","uint64"] :=
  integerValue_classes cls v

example : integerValue (scalar "uint16" 67) = some 67 :=
  (integerValue_classes "uint16" 67).mpr (by decide)

example (v : Int) :
    integerValue (scalar "char" v) = none ∧ integerValue (scalar "logical" v) = none ∧
    integerValue (scalar "cell" v) = none ∧ integerValue (row [num v]) = none ∧
    integerValue (scalar "string" v) = none ∧ integerValue (scalar "struct" v) = none ∧
    integerValue nan = none ∧ integerValue (.array "double" [1] [some v]) = none :=
  integerValue_rejects v

example : integerValue (normalizeLogical (scalar "logical" 1)) = some 1 :=
  (normalized_integer "logical" 1).mpr (by decide)

example (v : Value) : validateValues (scalar "logical" 0) v = .bypass :=
  validate_zero "logical" (by decide) v

example : validateValues (scalar "uint16" 67) (scalar "logical" 1) = .draw :=
  validate_scalars 67 1 "uint16" "logical" (by decide) (by decide)

example (hash : Hash) (e : Editor) (ok : e.correctMask = true) (first : e.active = false) :
    initializeTap hash e 67 ('A'.toNat : Int) "double" "char" = [.invalid .nonnegativeLatency] :=
  char_latency_rejected hash e ok first

example (hash : Hash) (e : Editor) (ok : e.correctMask = true) (first : e.active = false) :
    initializeTap hash e ('A'.toNat : Int) 64 "char" "double" = [.invalid .depth] :=
  char_depth_rejected hash e ok first

example : directHandles "a" [("a",3),("a",1)] = [1,3] := reuse_identity.2.1

example (hash : Hash) (e : Editor) (ok : e.correctMask = true) (first : e.active = false) :
    initializeTap hash e 2 1 "double" "double" = [.invalid (.shortRing
      "delay_bram_init: delay value (2) must exceed BRAM latency (1) by at least two clocks.")] :=
  diagnostic_before_cache hash e ok first 2 1 "double" "double" (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)

example (hash : Hash) (a b : Args) (h : encode a ≠ encode b) (t : Value) :
    bramHit hash (saveState hash false a) b t = false := collision_miss hash a b h t

example (hash : Hash) (xs : Args) (s : Saved) (t : Value) (h : bramHit hash s xs t = true) :
    s.snapshot = some (encode xs) := ((hit_iff hash s xs t).mp h).2.2.1

example (hash : Hash) (d b : Int) (dc bc : String) :
    bramHit hash (saveState hash false (tapKey d b dc bc)) (tapKey d b dc bc)
      (timing d b dc bc) = true := fresh_hit hash d b dc bc

example (hash : Hash) (e : Editor) (b : Int) (dc bc : String)
    (depth : dc ∈ scalarClasses) (ok : e.correctMask = true) (first : e.active = false)
    (valid : e.emptyError = false)
    (miss : bramHit hash e.previous (tapKey 0 b dc bc) (num 0) = false ∨ e.pending = true)
    (recovered : e.stillPending = false) :
    initializeTap hash e 0 b dc bc =
      [.checkGraph,.munge,.invalidate,.deleteLines,.place bypassChild,
       .restore (restoreTap e.left e.right).2.2,.clean,.save (tapKey 0 b dc bc)] :=
  zero_redraw hash e b dc bc depth ok first valid miss recovered

example : (restoreTap .absent .dangling).1 = .driven "din/1" :=
  (repair_parent .absent .dangling (by simp) (by simp)).1

example : readArgs [] = (num 0,num 2,chars "off",chars "off") := lookup_contract.1

example (d b : Int) (dc bc : String) :
    (tapKey d b dc bc).map Prod.fst =
      ["defaults","tap_child","DelayLen","bram_latency","use_dsp48","async","exact_bram_timing"] := by
  rw [tap_key_order]
  rfl

example : isequal (chars "Ā") (num 256) = true := equality_boundaries.2.1

example (g : Graph) (hash : Hash) (e : Editor)
    (ok : e.correctMask = true) (first : e.active = false)
    (hd : 0 < g.raw.delay) (hd' : g.raw.delay ≤ 9007199254740992)
    (hb : 0 < g.raw.bramLatency) (hb' : g.raw.bramLatency ≤ 9007199254740992)
    (short : g.raw.delay ≤ g.raw.bramLatency + 1) :
    compileGraph g = none :=
  (short_delay_refused g hash e ok first "double" "double" (by decide) (by decide) hd hd' hb hb' short).2.2

example (c : Config) (hz : c.raw.delay = 0) (hash : Hash)
    (e : Editor) (ok : e.correctMask = true) (first : e.active = false)
    (valid : e.emptyError = false) (restored : e.stillPending = false)
    (legacy : e.previous.version = none) (left : e.left = .dangling) (right : e.right = .absent)
    (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    ∃ out, executeGraph c (sourceGraph c.raw) types input t = some out ∧
      out.dout.bits = (input t).din ∧ out.syncOut = (input t).sync ∧
      PublicContract c types input t out :=
  (zero_from_legacy c hz hash e ok first valid restored legacy left right types input t).2.2.2

example (hash : Hash) (b : Int) :
    bramHit hash (saveState hash false (tapKey 0 b "uint32" "double"))
      (tapKey 0 b "double" "double") (timing 0 b "double" "double") = false :=
  tap_collision_miss hash 0 b 0 b "uint32" "double" "double" "double" (.inr (.inr (.inl (by decide))))

example (xs : Args) :
    getVar "DelayLen" [("defaults",encode xs)] = getVar "DelayLen" xs :=
  recursive_defaults "DelayLen" xs (by decide)

example (hash : Hash) (xs : Args) (k : String) (v : Int) :
    sameState hash { saveState hash false xs with version := some (scalar k v) } xs = true ↔ v = 3 :=
  exact_version_gate hash xs k v

example (ca cb : String) (sa sb : List Nat) (a b : List (Option Int)) :
    sameValues (.array ca sa a) (.array cb sb b) = true ↔ ca = cb ∧ sa = sb ∧ a = b :=
  (array_comparison ca cb sa sb a b).2.2

example (r : RawConfig) (settings : List Setting) (bad : settings ≠ sourceSettings ++ parentExtras) :
    compileGraph { sourceGraph r with wires := sourceWires, settings := settings } = none :=
  reject_wire_or_parameter r sourceWires settings (.inr bad)

end CasperLean.Tap.PublicClient
