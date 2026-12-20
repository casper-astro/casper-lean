import CasperLean.Candidates

namespace Casper.AddrBramVacc.Client

example (c : Configuration) (h : Legal c) (bi : Int) (din : Nat → Int)
    (newAcc : Nat → Bool) (T : Nat) :
    run c bi din newAcc T = contractTrace c h bi din newAcc T :=
  run_complete c h bi din newAcc T

example (c : Configuration) (h : Legal c) (bi : Int) (din : Nat → Int)
    (newAcc : Nat → Bool) (t : Nat) :
    (taggedPublicSample c bi din newAcc t).1 = publicSpec c h bi din newAcc t ∧
    (taggedPublicSample c bi din newAcc t).2 =
      outputEventHistory c.span (by have := h.1; omega) (controlPulseSpec c.span newAcc) t :=
  taggedPublic_complete c h bi din newAcc t

example (a : Arithmetic) (w : Nat) (bi bo inputCode feedbackCode : Int) (pulse : Bool) :
    sourceAdder a w bi bo inputCode feedbackCode pulse =
      wrap w (quantize bi bo inputCode + if pulse then 0 else feedbackCode) :=
  sourceAdder_code_exact a w bi bo inputCode feedbackCode pulse

example (n w : Nat) (hn : 7 ≤ n) (din : Nat → Int) (p : Nat → Bool) (t : Nat) :
    feedback n w din p (t + n) = wrap w (din t + if p t then 0 else feedback n w din p t) :=
  feedback_recurrence n w din p t hn

/- The public import exposes the full directed graph of each subsystem. -/
example :
    sourceWires.filter (fun w => w.system == "system_1") = [
      sourceRoute "system_1" "Delay4" 1 "Counter" 1,
      sourceRoute "system_1" "Delay2" 1 "dout" 1,
      sourceRoute "system_1" "Delay1" 1 "we" 1,
      sourceRoute "system_1" "Counter" 1 "addr" 1,
      sourceRoute "system_1" "Delay8" 1 "Adder" 1,
      sourceRoute "system_1" "Constant" 1 "Mux" 3,
      sourceRoute "system_1" "Mux" 1 "Adder" 2,
      sourceRoute "system_1" "pulse_ext" 1 "Delay1" 1,
      sourceRoute "system_1" "pulse_ext" 1 "Mux" 1,
      sourceRoute "system_1" "din" 1 "Delay8" 1,
      sourceRoute "system_1" "new_acc" 1 "EdgeDelay" 1,
      sourceRoute "system_1" "new_acc" 1 "EdgeAnd" 2,
      sourceRoute "system_1" "new_acc" 1 "pulse_ext" 1,
      sourceRoute "system_1" "EdgeDelay" 1 "EdgeInv" 1,
      sourceRoute "system_1" "EdgeInv" 1 "EdgeAnd" 1,
      sourceRoute "system_1" "EdgeAnd" 1 "Delay4" 1,
      sourceRoute "system_1" "delay_bram" 1 "Delay2" 1,
      sourceRoute "system_1" "delay_bram" 1 "Mux" 2,
      sourceRoute "system_1" "Adder" 1 "delay_bram" 1] :=
  source_accumulator_routes

example :
    sourceWires.filter (fun w => w.system == "system_12") = [
      sourceRoute "system_12" "Single Port RAM" 1 "Out1" 1,
      sourceRoute "system_12" "Counter" 1 "Single Port RAM" 1,
      sourceRoute "system_12" "In1" 1 "Single Port RAM" 2,
      sourceRoute "system_12" "Constant2" 1 "Single Port RAM" 3] :=
  source_bram_routes

example :
    sourceWires.filter (fun w => w.system == "system_13") = [
      sourceRoute "system_13" "posedge" 1 "Counter3" 1,
      sourceRoute "system_13" "posedge" 1 "Armed" 1,
      sourceRoute "system_13" "posedge" 1 "Armed" 2,
      sourceRoute "system_13" "in" 1 "posedge" 1,
      sourceRoute "system_13" "Relational5" 1 "Gate" 1,
      sourceRoute "system_13" "Armed" 1 "Gate" 2,
      sourceRoute "system_13" "Gate" 1 "out" 1,
      sourceRoute "system_13" "Gate" 1 "Counter3" 2,
      sourceRoute "system_13" "Constant5" 1 "Relational5" 2,
      sourceRoute "system_13" "Counter3" 1 "Relational5" 1] :=
  source_pulse_routes

example :
    sourceWires.filter (fun w => w.system == "system_18") = [
      sourceRoute "system_18" "Logical" 1 "Out" 1,
      sourceRoute "system_18" "In" 1 "Logical" 2,
      sourceRoute "system_18" "In" 1 "Delay" 1,
      sourceRoute "system_18" "Inverter" 1 "Logical" 1,
      sourceRoute "system_18" "Delay" 1 "Inverter" 1] :=
  source_posedge_routes

/- Initializer, configuration and embedded control contracts through the public import. -/
example (p : Parameters) :
    resolve p = none ↔ p.vectorLength < 8 ∨ p.bitWidth < 1 ∨ 4096 < p.bitWidth ∨
      p.binaryPoint < 0 ∨ p.bitWidth < p.binaryPoint :=
  resolve_bounds p

example :
    libraryDefaults = ⟨16, 32, 0, .signed⟩ ∧ initializerFallbacks = [] :=
  exact_defaults

example (a : Arithmetic) :
    resolve ⟨8, 1, 0, a⟩ = some ⟨8, 1, 0, a⟩ ∧
    resolve ⟨8, 4096, 4096, a⟩ = some ⟨8, 4096, 4096, a⟩ :=
  minimum_configuration a

example (n w b : Int) (a : Arithmetic) :
    callback ⟨n, w, b, a⟩ =
      [("vec_len", .number "double" n),
       ("arith_type", .text (match a with | .signed => "Signed" | .unsigned => "Unsigned")),
       ("n_bits", .number "double" w), ("bin_pt", .number "double" b)] :=
  callback_exact n w b a

example (name : String) (v : Value) (xs ys : Args)
    (missing : xs.lookup name = none) :
    getVar (xs ++ (name, v) :: ys) name = v ∧ getVar xs name = .nan :=
  lookup_first name v xs ys missing

example (xs : Args) :
    readFields xs = ⟨(xs.lookup "vec_len").getD .nan, (xs.lookup "arith_type").getD .nan,
      (xs.lookup "n_bits").getD .nan, (xs.lookup "bin_pt").getD .nan,
      xs.filter (fun p => decide (p.1 ≠ "vec_len" ∧ p.1 ≠ "n_bits" ∧
        p.1 ≠ "bin_pt" ∧ p.1 ≠ "arith_type"))⟩ :=
  fields_exact xs

example (cls s : String) (i : Int) :
    scalar (.logical true) = some 1 ∧ scalar (.logical false) = some 0 ∧
    scalar (.number cls i) = some i ∧ scalar (.text s) = none ∧
    scalar (.opaque s) = none ∧ scalar (.empty s) = none ∧ scalar .nan = none :=
  scalar_cases cls s i

example (r : EditRead) :
    emptyError r = true ↔ r.evaluated ∧ r.nonempty ∧
      (r.edit = false ∨ r.resolvedEmpty ≠ some true) :=
  empty_error_exact r

example (observe : String → EditRead) (key : Args) :
    emptyFault observe key = true ↔
      ∃ name token, (name, Value.empty token) ∈ key ∧ emptyError (observe name) = true :=
  empty_check_exact observe key

example (names : List String) :
    identify names =
      if "delay_bram" ∈ names ∧ "addr" ∈ names ∧ "we" ∈ names then some .address
      else if "delay_bram" ∈ names ∧ "valid" ∈ names then some .simple
      else if "Dual Port RAM" ∈ names ∧ "valid_in" ∈ names ∧ "sync_out" ∈ names then
        some .asyncGraph else none :=
  graph_priority names

example :
    required .address = ["Constant", "Adder", "delay_bram", "pulse_ext", "Counter", "Delay8", "Mux"] ∧
    required .simple = ["Constant", "Adder", "delay_bram", "pulse_ext", "din", "Mux"] ∧
    required .asyncGraph =
      ["Constant", "Adder", "Dual Port RAM", "Constant1", "spect_cnt2", "Delay", "Mux"] ∧
    identify catalogChildren = some .address ∧
    (required .address).all catalogChildren.contains = true :=
  required_children

example (n : Int) :
    lengthGuard n .address = (if 8 ≤ n then none else some .shortVector) ∧
    lengthGuard n .simple = (if 6 ≤ n then none else some .shortVector) ∧
    lengthGuard n .asyncGraph =
      (if n < 3 ∨ 1023 < n then some .depth else if n ≤ 53 then none else some .terminal) :=
  graph_lengths n

example (mask : String) (children : List String) (f : Fields) :
    let n := (scalar f.len).getD (-1)
    let w := (scalar f.bits).getD (-1)
    let b := (scalar f.point).getD (-1)
    preflight mask children f =
      if mask = "simple_bram_vacc" then
        if n < 1 then .error .vectorLength
        else if w < 1 ∨ 4096 < w then .error .bitWidth
        else if b < 0 ∨ w < b then .error .binaryPoint
        else match identify children with
          | none => .error .graph
          | some g =>
            if (required g).all children.contains then
              match lengthGuard n g with
              | none => .ok g
              | some e => .error e
            else .error .graph
      else .error .mask :=
  preflight_order mask children f

example (p : Parameters) :
    preflight "simple_bram_vacc" catalogChildren (readFields (callback p)) =
      if p.vectorLength < 1 then .error .vectorLength
      else if p.bitWidth < 1 ∨ 4096 < p.bitWidth then .error .bitWidth
      else if p.binaryPoint < 0 ∨ p.bitWidth < p.binaryPoint then .error .binaryPoint
      else if p.vectorLength < 8 then .error .shortVector else .ok .address :=
  catalog_validation p

example (p : Parameters) :
    preflight "simple_bram_vacc" catalogChildren (readFields (callback p)) = .ok .address ↔
      ∃ c, resolve p = some c :=
  validation_iff_resolved p

example (c : Context) (args : Args)
    (bad : c.mask ≠ "simple_bram_vacc") :
    initializeModel c args = .rejected .mask :=
  initializer_mask_priority c args bad

example (c : Context) (args : Args) :
    initializeModel c args =
      match preflight c.mask c.children (readFields args) with
      | .error e => .rejected e
      | .ok .simple => .sibling .simple
      | .ok .asyncGraph => .sibling .asyncGraph
      | .ok .address => addressInit c args (readFields args) :=
  initializer_dispatch c args

example (c : Context) (p : Parameters)
    (hm : c.mask = "simple_bram_vacc") (hc : c.children = catalogChildren) (bad : ¬Supported p) :
    initializeModel c (callback p) = .rejected
      (if p.vectorLength ≤ 0 then .vectorLength
       else if p.bitWidth ≤ 0 ∨ 4096 < p.bitWidth then .bitWidth
       else if p.binaryPoint < 0 ∨ p.binaryPoint > p.bitWidth then .binaryPoint
       else .shortVector) :=
  initializer_rejects_invalid c p hm hc bad

example (c : Context) (a : Arithmetic)
    (hm : c.mask = "simple_bram_vacc") (hc : c.children = catalogChildren) :
    initializeModel c (callback ⟨6, 32, 0, a⟩) = .rejected .shortVector ∧
    initializeModel c (callback ⟨7, 32, 0, a⟩) = .rejected .shortVector ∧
    ¬ childRejects ⟨7, 32, 0, a⟩ :=
  six_and_seven_rejected c a hm hc

example (c : Context) (p : Parameters)
    (hm : c.mask = "simple_bram_vacc") (hc : c.children = catalogChildren) (ok : Supported p) :
    initializeModel c (callback p) = addressInit c (callback p) (readFields (callback p)) :=
  initializer_legal c p hm hc ok

example (a : Value) :
    popupTypes a =
      if a = .text "Signed" ∨ a = .text "Signed (2's comp)" ∨ a = .text "Signed  (2's comp)"
      then (.text "Signed (2's comp)", .text "Signed  (2's comp)") else (a, a) :=
  popup_exact a

example (ws : Args) (f : Fields) :
    bindings ws f =
      ⟨decide ((ws.lookup "vec_len").bind scalar = some (integerField f.len)),
       decide ((ws.lookup "n_bits").bind scalar = some (integerField f.bits)),
       decide ((ws.lookup "bin_pt").bind scalar = some (integerField f.point))⟩ :=
  bindings_exact ws f

example (f : Fields) (m : Bindings) :
    stateKey f m =
     ("block_version", .number "double" 3) :: ("vacc_expr_version", .number "double" 4) ::
     ("vacc_variant", .text "addr_bram_vacc") :: ("vec_len", f.len) ::
     ("n_bits", f.bits) :: ("bin_pt", f.point) :: ("arith_type", f.arith) ::
     ("vec_len_mask_bound", .logical m.len) :: ("n_bits_mask_bound", .logical m.bits) ::
     ("bin_pt_mask_bound", .logical m.point) :: f.extras :=
  key_exact f m

example (s : Saved) (h : Args → Nat) (key : Args) :
    sameState s h key = true ↔ s.snapshot = some (3, h key, key) :=
  cache_exact s h key

example (h : Args → Nat) (a b : Args) (diff : a ≠ b) :
    sameState (saveState false h a) h b = false :=
  cache_collision_misses h a b diff

example (h : Args → Nat) (key : Args) :
    saveState true h key = ⟨none, key, true⟩ ∧
    saveState false h key = ⟨some (3, h key, key), key, true⟩ ∧
    sameState (saveState false h key) h key = true ∧
    sameState (saveState true h key) h key = false :=
  save_exact h key

example (d : Drawing) (f : Fields) :
    let n := integerField f.len
    let w := Value.number "double" (integerField f.bits)
    let b := Value.number "double" (integerField f.point)
    reusable d f = true ↔
      d.inputOne ∧ d.inputTwo ∧ d.feedback ∧
      d.constant = some ((popupTypes f.arith).1, w, b) ∧
      d.adder = some ((popupTypes f.arith).2, w, b) ∧
      d.delay.evaluated ∧ d.delay.resolved = some (.number "double" (n - 4)) ∧
      d.delay.workspace = some (.number "double" (n - 4)) ∧
      d.pulse.evaluated ∧ d.pulse.resolved = some (.number "double" n) ∧
      d.pulse.workspace = some (.number "double" n) ∧
      d.counter = some (.text "Count Limited", .number "double" (n - 1), .number "double" (sourceCeilLog2 n.toNat)) :=
  drawing_exact d f

example (args : Args) (f : Fields) (m : Bindings) :
    let n := integerField f.len
    let d := if m.len then "double(vec_len) - 4" else toString (n - 4)
    let p := if m.len then "double(vec_len)" else toString n
    let kt := if m.len then "double(vec_len) - 1" else toString (n - 1)
    let kb := if m.len then "nextpow2(double(vec_len))" else toString (sourceCeilLog2 n.toNat)
    let w := if m.bits then "double(n_bits)" else toString (integerField f.bits)
    let b := if m.point then "double(bin_pt)" else toString (integerField f.point)
    redraw args f m =
      [.munge args, .ensureActive "Constant", .ensureActive "Adder", .ensureActive "delay_bram",
       .ensureActive "pulse_ext", .ensureActive "Counter",
       .restore "delay_bram" "DelayLen" d (n - 4), .restore "pulse_ext" "pulse_len" p n,
       .write "delay_bram" [("DelayLen", .text d)], .write "pulse_ext" [("pulse_len", .text p)],
       .write "Counter" [("cnt_type", .text "Count Limited"), ("cnt_to", .text kt), ("n_bits", .text kb)],
       .write "Constant" [("arith_type", (popupTypes f.arith).1), ("n_bits", .text w), ("bin_pt", .text b)],
       .write "Adder" [("arith_type", (popupTypes f.arith).2), ("n_bits", .text w), ("bin_pt", .text b)],
       .connectMissing "Delay8" 1 "Adder" 1, .connectMissing "Mux" 1 "Adder" 2,
       .connectMissing "Adder" 1 "delay_bram" 1] :=
  redraw_exact args f m

example (c : Context) (args : Args) (f : Fields) (m : Bindings) :
    let plan := redraw args f m
    let key := stateKey f m
    let n := integerField f.len
    let d := c.final
    repair c args f m =
      match c.failedEdge with
      | some i => .failed (plan.take (13 + (i.val + 1))) .connect
      | none =>
        if d.inputOne ∧ d.inputTwo ∧ d.feedback then
          if d.delay.evaluated ∧ d.delay.resolved = some (doubleVal (n - 4)) ∧
              d.delay.workspace = some (doubleVal (n - 4)) ∧ d.pulse.evaluated ∧
              d.pulse.resolved = some (doubleVal n) ∧ d.pulse.workspace = some (doubleVal n)
          then .configured plan ⟨if c.library then none else some (3, c.hash key, key), key, true⟩
          else .failed plan .numericBinding
        else .failed plan .wiring :=
  repair_exact c args f m

example (c : Context) (args : Args) (f : Fields) :
    let m := bindings c.ws f
    let k := stateKey f m
    addressInit c args f =
      if emptyFault c.observe k then .rejected .emptyParameter
      else if c.old.snapshot = some (3, c.hash k, k) ∧ reusable c.initial f then .unchanged
      else repair c args f m :=
  address_paths c args f

example (c : Context) (args : Args) :
    let f := readFields args
    let key := stateKey f (bindings c.ws f)
    initializeModel c args = .unchanged ↔
      preflight c.mask c.children f = .ok .address ∧ emptyFault c.observe key = false ∧
      c.old.snapshot = some (3, c.hash key, key) ∧ reusable c.initial f :=
  initializer_reuse_iff c args

example (c : Context) (p : Parameters)
    (hm : c.mask = "simple_bram_vacc") (hc : c.children = catalogChildren) (ok : Supported p) :
    let f := readFields (callback p)
    let m := bindings c.ws f
    let key := stateKey f m
    initializeModel c (callback p) =
      if c.old.snapshot = some (3, c.hash key, key) ∧ reusable c.initial f then .unchanged
      else repair c (callback p) f m :=
  catalog_paths c p hm hc ok

example (span period : Nat) (x : Nat → Bool) (t k : Nat)
    (rise : x t = true ∧ (t = 0 ∨ x (t - 1) = false))
    (quiet : ∀ j, t < j → j ≤ t + k → ¬(x j = true ∧ x (j - 1) = false)) :
    pulseSelect span (controlRun span period x (t + 1 + k)) = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).we = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).address = k % period :=
  control_restart_window span period x t k rise quiet

example (span period : Nat) (x : Nat → Bool) (t k : Nat)
    (before : t = 0 ∨ x (t - 1) = false)
    (high : ∀ j, t ≤ j → j ≤ t + k → x j = true) :
    pulseSelect span (controlRun span period x (t + 1 + k)) = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).we = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).address = k % period :=
  control_held_window span period x t k before high

example (span period k : Nat) :
    (controlRun span period (fun _ => true) (k + 2)).address = k % period ∧
    (controlRun span period (fun _ => true) (k + 2)).we = decide (k < span) :=
  control_held_level_sweep span period k

example :
    (List.range 10).map (fun t => pulseSelect 4 (controlRun 4 4 (fun _ => true) t)) =
      [false, true, true, true, true, false, false, false, false, false] :=
  pulse_four_ten_clocks

example (c : Configuration) (bi : Int) (din : Nat → Int) (newAcc : Nat → Bool) (t : Nat)
    (quiet : ∀ s, s < t → newAcc s = false) :
    (publicSample c bi din newAcc t).we = false :=
  public_cold_start_quiet c bi din newAcc t quiet

example (c : Configuration) (legal : Legal c) (bi : Int)
    (din : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (publicSample c bi din newAcc t).addr < c.span :=
  public_address_in_bounds c legal bi din newAcc t

example (c : Configuration) (bi : Int) (din : Nat → Int) (newAcc : Nat → Bool)
    (t k : Nat) (before : t = 0 ∨ newAcc (t - 1) = false)
    (high : ∀ j, t ≤ j → j ≤ t + k → newAcc j = true) (hk : k < c.span) :
    (publicSample c bi din newAcc (t + 2 + k)).we = true ∧
    (publicSample c bi din newAcc (t + 2 + k)).addr = k :=
  public_held_high_window c bi din newAcc t k before high hk

#check address_counter_settings
#check gate_settings
#check public_held_high_no_overwrite

example (u : Nat → Bool) (t : Nat) :
    (controlRun 9 9 u t).address < 9 :=
  controlAddress_bounded 9 9 (by decide) u t

example (c : Configuration) (bi : Int) (din : Nat → Int) (u : Nat → Bool) (t : Nat) :
    (publicSample c bi din u t).we = true ↔
      ∃ r, r + 2 ≤ t ∧ risingInput u r = true ∧ t ≤ r + 1 + c.span :=
  public_write_iff_recent_edge c bi din u t

/- Catalog and public integration. -/
example (p : Parameters) :
    reusable (catalogDrawing p) (readFields (callback p)) = true :=
  catalog_drawing_matches p

example (c : Context) (p : Parameters) (ok : Supported p) :
    let args := callback p
    let f := readFields args
    let m := bindings c.ws f
    let key := stateKey f m
    let saved : Saved := ⟨some (3, c.hash key, key), key, true⟩
    let cold := { c with
      mask := "simple_bram_vacc", children := catalogChildren,
      old := ⟨none, [], false⟩, failedEdge := none, final := catalogDrawing p, library := false }
    initializeModel cold args = .configured (redraw args f m) saved ∧
    initializeModel { cold with old := saved, initial := catalogDrawing p } args = .unchanged :=
  catalog_redraw_then_hit c p ok

example (c : Configuration) (legal : Legal c) (bi : Int)
    (din : Nat → Int) (x : Nat → Bool) (t : Nat)
    (rise : x t = true ∧ (t = 0 ∨ x (t - 1) = false)) :
    (publicSample c bi din x (t + 2)).addr = 0 ∧
    (publicSample c bi din x (t + 2)).we = true ∧
    (publicSample c bi din x (t + c.span + 2)).dout =
      quantize bi c.binaryPoint (din (t + 1)) % (2 ^ c.width : Int) :=
  public_restart_clears c legal bi din x t rise

end Casper.AddrBramVacc.Client
