import CasperLean.Candidates

/- External client: explicit expected types for the public family API.
There are no new theorem declarations in this file. -/
namespace Casper.SimpleBramVacc.PublicClient
open Casper.SimpleBramVacc

#check (complete_configuration_partition : ∀ (r : RawConfig),
    (resolve r = .error .vecLen ↔ r.vecLen ≤ 0) ∧
    (resolve r = .error .nBits ↔ 0 < r.vecLen ∧ (r.nBits < 1 ∨ r.nBits > 4096)) ∧
    (resolve r = .error .binPt ↔ 0 < r.vecLen ∧ 1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧
      (r.binPt < 0 ∨ r.binPt > r.nBits)) ∧
    (resolve r = .error .vaccVectorLength ↔ 1 ≤ r.vecLen ∧ r.vecLen ≤ 5 ∧
      1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧ 0 ≤ r.binPt ∧ r.binPt ≤ r.nBits) ∧
    ((∃ c, resolve r = .ok c) ↔ 6 ≤ r.vecLen ∧ 1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧
      0 ≤ r.binPt ∧ r.binPt ≤ r.nBits))

#check (resolved_parameters : ∀ (r : RawConfig) (c : Config)
    (_h : resolve r = .ok c), c.raw = r)

#check (resolve_roundtrip : ∀ (c : Config), resolve c.raw = .ok c)

#check (length_ge_six : ∀ (c : Config), 6 ≤ c.length)

#check (length_five_rejected : ∀ (w b : Int) (a : ArithmeticMode)
    (_hw : 1 ≤ w ∧ w ≤ 4096) (_hb : 0 ≤ b ∧ b ≤ w),
    resolve ⟨5, w, b, a⟩ = .error .vaccVectorLength)

#check (simple_ring_contract : ∀ (r : RawConfig) (c : Config) (_h : resolve r = .ok c),
    6 ≤ r.vecLen ∧ 1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧ 0 ≤ r.binPt ∧ r.binPt ≤ r.nBits ∧
    c.length = r.vecLen ∧ (c.memorySize : Int) = r.vecLen - 4 ∧
    1 ≤ (c.memorySize : Int) - 1 ∧ c.width = r.nBits ∧
    c.binaryPoint = r.binPt ∧ c.arithmetic = r.arithmetic)

#check (default_configuration :
    maskDefaults = ⟨8, 32, 0, .signed⟩ ∧ initializerFallbackDefaults = [] ∧
    resolve maskDefaults = .ok ⟨4, by decide, 32, by decide, 0, .signed, by decide, by decide⟩)

#check (scalar_contract : ∀ (cls : NumericClass) (m n : Int) (b : Bool)
    (s payload : String) (shape : List Nat),
    scalar (.number cls m) = some m ∧ scalar (.logical b) = some (if b then 1 else 0) ∧
    scalar (.text s) = none ∧ scalar .nan = none ∧
    scalar (.invalid s shape payload) = none ∧
    (numericEqual (.number cls m) n = true ↔ m = n) ∧
    (numericEqual (.logical b) n = true ↔ (if b then 1 else 0) = n) ∧
    numericEqual .nan n = false)

#check (argument_contract : ∀ (k name : String) (v : Value) (xs : Args),
    getValue name [] = .nan ∧
    getValue name ((k,v) :: xs) = (if k = name then v else getValue name xs) ∧
    extras [] = [] ∧ extras ((k,v) :: xs) =
      if k = "vec_len" ∨ k = "arith_type" ∨ k = "n_bits" ∨ k = "bin_pt"
      then extras xs else (k,v) :: extras xs)

#check (callback_contract : ∀ (l a w b : Value) (tail : Args),
    callback l a w b = [("vec_len",l), ("arith_type",a), ("n_bits",w), ("bin_pt",b)] ∧
    callback (doubleValue 8) (.text "Signed") (doubleValue 32) (doubleValue 0) =
      [("vec_len",.number .double 8), ("arith_type",.text "Signed"),
       ("n_bits",.number .double 32), ("bin_pt",.number .double 0)] ∧
    let xs := callback l a w b ++ tail
    getValue "vec_len" xs = l ∧ getValue "arith_type" xs = a ∧
    getValue "n_bits" xs = w ∧ getValue "bin_pt" xs = b ∧ extras xs = extras tail)

#check (dispatch_contract : ∀ (h : Children),
    variant h = (if h "delay_bram" ∧ h "addr" ∧ h "we" then some .addr
      else if h "delay_bram" ∧ h "valid" then some .simple
      else if h "Dual Port RAM" ∧ h "valid_in" ∧ h "sync_out" then some .async else none) ∧
    (variant h = none → ∀ l, graphGuard h l = .error .graph))

#check (graph_contract : ∀ (h : Children) (l : Int),
    (variant h = some .simple → graphGuard h l =
      if h "Constant" ∧ h "Adder" ∧ h "delay_bram" ∧ h "pulse_ext" ∧ h "din" ∧ h "Mux"
      then if l ≤ 5 then .error .vectorLength else .ok .simple else .error .graph) ∧
    (variant h = some .addr → graphGuard h l =
      if h "Constant" ∧ h "Adder" ∧ h "delay_bram" ∧ h "pulse_ext" ∧ h "Counter" ∧
        h "Delay8" ∧ h "Mux"
      then if l ≤ 7 then .error .vectorLength else .ok .addr else .error .graph) ∧
    (variant h = some .async → graphGuard h l =
      if h "Constant" ∧ h "Adder" ∧ h "Dual Port RAM" ∧ h "Constant1" ∧ h "spect_cnt2" ∧
        h "Delay" ∧ h "Mux"
      then if l < 3 ∨ l > 1023 then .error .depth
        else if 54 ≤ l then .error .terminal else .ok .async else .error .graph))

#check (validation_contract : ∀ (mask : String) (xs : Args),
    validate mask xs =
      if mask = "simple_bram_vacc" then
        match scalar (getValue "vec_len" xs) with
        | none => .error .vecLen
        | some l => if 1 ≤ l then
            match scalar (getValue "n_bits" xs) with
            | none => .error .nBits
            | some w => if 1 ≤ w ∧ w ≤ 4096 then
                match scalar (getValue "bin_pt" xs) with
                | none => .error .binPt
                | some b => if 0 ≤ b ∧ b ≤ w then .ok ⟨l,w,b⟩ else .error .binPt
              else .error .nBits
          else .error .vecLen
      else .error .maskType)

#check (popup_contract : ∀ (a : Value),
    typePair a = if a = .text "Signed" ∨ a = .text "Signed (2's comp)" ∨
      a = .text "Signed  (2's comp)" then (.text "Signed (2's comp)", .text "Signed  (2's comp)")
      else (a,a))

#check (bindings_contract : ∀ (ws : Args) (d : Dimensions),
    ((bindings ws d).length = true ↔ scalar (getValue "vec_len" ws) = some d.length) ∧
    ((bindings ws d).width = true ↔ scalar (getValue "n_bits" ws) = some d.width) ∧
    ((bindings ws d).point = true ↔ scalar (getValue "bin_pt" ws) = some d.point))

#check (state_key_contract : ∀ (xs : Args) (p : Bindings),
    stateKey xs p = [("block_version", .number .double 3), ("vacc_expr_version", .number .double 4),
      ("vacc_variant", .text "simple_bram_vacc"), ("vec_len", getValue "vec_len" xs),
      ("n_bits", getValue "n_bits" xs), ("bin_pt", getValue "bin_pt" xs),
      ("arith_type", getValue "arith_type" xs), ("vec_len_mask_bound", .logical p.length),
      ("n_bits_mask_bound", .logical p.width), ("bin_pt_mask_bound", .logical p.point)] ++
      xs.filter (fun e => !(["vec_len", "n_bits", "bin_pt", "arith_type"].contains e.1)))

#check (matlab_isequal_int_contract : ∀ (v : Value) (n : Int),
    matlabIsequalInt v n = true ↔ scalar v = some n ∨
      ∃ ch, v = .text (String.singleton ch) ∧ ch.toNat ≤ 65535 ∧ (ch.toNat : Int) = n)

#check (version_three_iff : ∀ (v : Value),
    matlabIsequalInt v 3 = true ↔
      scalar v = some 3 ∨ v = .text (String.singleton (Char.ofNat 3)))

#check (cache_contract : ∀ (old : Cache) (key : Args) (hashcell : Args → Nat),
    sameState old key hashcell = true ↔
    (scalar old.version = some 3 ∨ old.version = .text (String.singleton (Char.ofNat 3))) ∧
    old.hash = some (hashcell key) ∧ old.row = some key)

#check (char_version_contract : ∀ (s : String) (key : Args) (hashcell : Args → Nat),
    (sameState ⟨.text s, some (hashcell key), some key⟩ key hashcell = true ↔
      s = String.singleton (Char.ofNat 3)) ∧
    sameState ⟨.text (String.singleton (Char.ofNat 3)), some (hashcell key), some key⟩ key hashcell = true ∧
    sameState ⟨.text (String.singleton (Char.ofNat 4)), some (hashcell key), some key⟩ key hashcell = false ∧
    sameState ⟨.text "3", some (hashcell key), some key⟩ key hashcell = false)

#check (class_only_miss : ∀ (a b : NumericClass) (_hne : a ≠ b) (n : Int)
    (p : Bindings) (w pt mode : Value) (hashcell : Args → Nat) (version : Value),
    let old := stateKey (callback (.number a n) mode w pt) p
    let new := stateKey (callback (.number b n) mode w pt) p
    sameState ⟨version, some (hashcell new), some old⟩ new hashcell = false)

#check (empty_contract : ∀ (edit : String → Edit) (k : String) (v : Value) (xs : Args),
    checkEmpties edit [] = none ∧
    checkEmpties edit ((k,v)::xs) =
      if isEmptyValue v = false then checkEmpties edit xs else
        match edit k with
        | .unresolved => some .evaluation
        | .nonEdit | .resolvedNonempty => some .emptyParam
        | .unchecked | .resolvedEmpty => checkEmpties edit xs)

#check (save_contract : ∀ (key : Args) (hashcell : Args → Nat) (k name : String) (v : Value),
    savedCache false key hashcell = ⟨.number .double 3, some (hashcell key), some key⟩ ∧
    savedCache true key hashcell = ⟨.nan, none, none⟩ ∧
    sameState (savedCache false key hashcell) key hashcell = true ∧
    sameState (savedCache true key hashcell) key hashcell = false ∧
    parameters [] name = none ∧ parameters (key ++ [(k,v)]) name =
      if k = name then some v else parameters key name)

#check (field_contract : ∀ (f : Field) (n : Int),
    fieldMatches f n = true ↔ f.present = true ∧ f.resolved = some (.number .double n) ∧
      (f.mask = none ∨ f.mask = some (true, .number .double n)))

#check (wiring_contract : ∀ (g : Diagram),
    edges = [("din","Adder",1), ("Mux","Adder",2), ("Adder","delay_bram",1)] ∧
    (intact g = true ↔ g.source "Adder" 1 = some ("din",0) ∧
      g.source "Adder" 2 = some ("Mux",0) ∧ g.source "delay_bram" 1 = some ("Adder",0)))

#check (format_contract : ∀ (g : Diagram) (block : String) (a : Value) (d : Dimensions),
    formatMatches g block a d = true ↔ g.active block ∧ g.popup block = some a ∧
      fieldMatches (g.field block "n_bits") d.width ∧ fieldMatches (g.field block "bin_pt") d.point)

#check (reuse_contract : ∀ (g : Diagram) (d : Dimensions) (a : Value) (hit : Bool),
    reusable g d a hit = true ↔ hit ∧ intact g ∧
      formatMatches g "Constant" (typePair a).1 d ∧ formatMatches g "Adder" (typePair a).2 d ∧
      g.active "delay_bram" ∧ fieldMatches (g.field "delay_bram" "DelayLen") (d.length - 2) ∧
      g.active "pulse_ext" ∧ fieldMatches (g.field "pulse_ext" "pulse_len") d.length)

#check (restore_contract : ∀ (s : BindingStatus) (block field expr : String) (n : Int),
    restore s block field expr n =
      if s.present then
        if s.evaluated then
          if s.dialog = expr ∧ s.workspace ≠ .number .double n
          then [.write block field ("(" ++ expr ++ ")")] else []
        else (if s.linked then [Action.unlink block] else []) ++
          [.evaluate block field, .write block field
            (if s.dialog = expr then "(" ++ expr ++ ")" else expr)]
      else [])

#check (munge_contract : ∀ (v : Value),
    munge true v = [] ∧ munge false v =
      if v = .text "unmask" then [.deactivate, .unmask]
      else if v = .text "dumbdown" then [.deactivate, .dumbdown] else [.deactivate])

#check (rewrite_contract : ∀ (site : Site) (xs : Args) (d : Dimensions) (p : Bindings),
    let dl := if p.length then "double(vec_len) - 2" else toString (d.length - 2)
    let pl := if p.length then "double(vec_len)" else toString d.length
    let w := if p.width then "double(n_bits)" else toString d.width
    let b := if p.point then "double(bin_pt)" else toString d.point
    let a := typePair (getValue "arith_type" xs)
    rewriteActions site xs d p =
      munge site.library (getValue "munge" xs) ++
      (["Constant","Adder","delay_bram","pulse_ext"].filter
        (fun n => !site.before.active n)).map Action.uncomment ++
      restore site.delay "delay_bram" "DelayLen" dl (d.length - 2) ++
      restore site.pulse "pulse_ext" "pulse_len" pl d.length ++
      [.write "delay_bram" "DelayLen" dl, .write "pulse_ext" "pulse_len" pl,
       .format "Constant" a.1 w b, .format "Adder" a.2 w b])

#check (connection_contract : ∀ (b : Bool) (a : LinkResult),
    let steps := if b then [Repair.removeInput, .add] else [.add]
    connect true ⟨b,a⟩ = ([],true) ∧
    connect false ⟨b,a⟩ = match a with
      | .added => (steps,true)
      | .noLine | .fanout => (steps,false)
      | .dangling ok => (steps ++ [.removeOutput,.add],ok))

#check (connections_contract : ∀ (a : Attempts) (e : Wire) (es : List Wire),
    connections a [] = ([],true) ∧
    connections a (e::es) =
      if (connect (a e).1 (a e).2).2 = false then ([.connect e],false)
      else (.connect e :: (connections a es).1, (connections a es).2))

#check (finish_contract : ∀ (site : Site) (key : Args) (d : Dimensions) (ok : Bool),
    finish site key d ok =
      if ok ∧ intact site.after then
        if site.after.active "delay_bram" ∧
           fieldMatches (site.after.field "delay_bram" "DelayLen") (d.length - 2) ∧
           site.after.active "pulse_ext" ∧ fieldMatches (site.after.field "pulse_ext" "pulse_len") d.length
        then ([.save key,.persist], .rebuilt (savedCache site.library key site.hashcell) (parameters key))
        else ([], .failed .numericBinding)
      else ([], .failed .graph))

#check (draw_contract : ∀ (site : Site) (a : Attempts) (xs : Args) (d : Dimensions),
    let key := stateKey xs (bindings site.workspace d)
    draw site a xs d =
      match checkEmpties site.edit key with
      | some e => ([], .failed e)
      | none =>
        if sameState site.old key site.hashcell ∧ intact site.before ∧
          formatMatches site.before "Constant" (typePair (getValue "arith_type" xs)).1 d ∧
          formatMatches site.before "Adder" (typePair (getValue "arith_type" xs)).2 d ∧
          lengthsMatch site.before d then ([], .reused)
        else
          let links := connections a [("din","Adder",1),("Mux","Adder",2),("Adder","delay_bram",1)]
          let result := finish site key d links.2
          (rewriteActions site xs d (bindings site.workspace d) ++ links.1 ++ result.1, result.2))

#check (initialization_contract : ∀ (mask : String) (xs : Args) (h : Children) (site : Site)
    (a : Attempts),
    (∀ e, validate mask xs = .error e → initializeBlock mask xs h site a = ([],.failed e)) ∧
    (∀ d, validate mask xs = .ok d →
      (∀ e, graphGuard h d.length = .error e → initializeBlock mask xs h site a = ([],.failed e)) ∧
      (graphGuard h d.length = .ok .addr → initializeBlock mask xs h site a = ([],.delegated .addr)) ∧
      (graphGuard h d.length = .ok .async → initializeBlock mask xs h site a = ([],.delegated .async)) ∧
      (graphGuard h d.length = .ok .simple → initializeBlock mask xs h site a = draw site a xs d)))

#check (stock_child_inventory :
    stockChildNames = ["new_acc", "din", "Adder", "Constant", "Mux",
      "delay_bram", "pulse_ext", "dout", "valid"])

#check (stock_children_iff :
    stockChildNames.length = 9 ∧ stockChildNames.Nodup ∧
    ∀ s, stockChildren s = true ↔
      s = "new_acc" ∨ s = "din" ∨ s = "Adder" ∨ s = "Constant" ∨ s = "Mux" ∨
      s = "delay_bram" ∨ s = "pulse_ext" ∨ s = "dout" ∨ s = "valid")

#check (stock_initialization : ∀ (r : RawConfig) (site : Site) (a : Attempts),
    initializeBlock "simple_bram_vacc" (rawArgs r) stockChildren site a =
      match resolve r with
      | .error e => ([], .failed (asFailure e))
      | .ok c => draw site a (rawArgs r) ⟨c.length, c.width, c.binaryPoint⟩)

#check (stock_adapter : ∀ (r : RawConfig),
    rawArgs r = [("vec_len",.number .double r.vecLen),
      ("arith_type",if r.arithmetic = .signed then .text "Signed" else .text "Unsigned"),
      ("n_bits",.number .double r.nBits), ("bin_pt",.number .double r.binPt)] ∧
    asFailure .vecLen = .vecLen ∧ asFailure .nBits = .nBits ∧
    asFailure .binPt = .binPt ∧ asFailure .vaccVectorLength = .vectorLength ∧
    variant stockChildren = some .simple)

#check (stock_five_stops : ∀ (w b : Int) (mode : ArithmeticMode) (site : Site) (a : Attempts)
    (_hw : 1 ≤ w ∧ w ≤ 4096) (_hb : 0 ≤ b ∧ b ≤ w),
    initializeBlock "simple_bram_vacc" (rawArgs ⟨5,w,b,mode⟩) stockChildren site a =
      ([], .failed .vectorLength))

#check (input_edge_exact : ∀ (u : Nat → Bool) (s : Nat),
    risingEdge u s = true ↔ u s = true ∧ (s = 0 ∨ u (s - 1) = false))

#check (held_interval_timing : ∀ (L s j : Nat) (u : Nat → Bool)
    (_before : s = 0 ∨ u (s - 1) = false)
    (_high : ∀ k, s ≤ k → k ≤ s + j → u k = true),
    valid L (controlRun L u (s + 1 + j)) = decide (j < L) ∧
    wordValid L (wordControlRun L u (s + 1 + j)) = decide (j < L))

#check (embedded_pulse_timing : ∀ (c : Config) (x : Nat → Sample) (u : Nat → Bool) (t : Nat),
    ((physicalOutput c x u t).valid = true ↔
      ∃ s, s < t ∧ u s = true ∧ (s = 0 ∨ u (s - 1) = false) ∧
        t ≤ s + c.length) ∧
    (output c x u t).valid = (physicalOutput c x u t).valid ∧
    wordValid c.length (wordControlRun c.length u t) = (physicalOutput c x u t).valid)

#check (embedded_pulse_restart : ∀ (c : Config) (x : Nat → Sample) (u : Nat → Bool)
    (s j : Nat) (_onset : u s = true) (_low : s = 0 ∨ u (s - 1) = false),
    (controlRun c.length u (s + 1)).count = 0 ∧
    (j < c.length → (physicalOutput c x u (s + 1 + j)).valid = true) ∧
    ((∀ k, s ≤ k → k ≤ s + j → u k = true) →
      (physicalOutput c x u (s + 1 + j)).valid = decide (j < c.length)))


#check (empty_shape_contract : ∀ (v : Value),
    isEmptyValue v = true ↔ v = .text "" ∨
      ∃ cls shape payload, v = .invalid cls shape payload ∧ 0 ∈ shape)

#check (stock_reuse_iff : ∀ (c : Config) (site : Site) (a : Attempts),
    let xs := rawArgs c.raw
    let d : Dimensions := ⟨c.length, c.width, c.binaryPoint⟩
    let key := stateKey xs (bindings site.workspace d)
    let g := site.before
    let popup := typePair (getValue "arith_type" xs)
    initializeBlock "simple_bram_vacc" xs stockChildren site a = ([],.reused) ↔
      checkEmpties site.edit key = none ∧
      (scalar site.old.version = some 3 ∨ site.old.version = .text (String.singleton (Char.ofNat 3))) ∧
      site.old.hash = some (site.hashcell key) ∧ site.old.row = some key ∧
      intact g ∧ formatMatches g "Constant" popup.1 d ∧ formatMatches g "Adder" popup.2 d ∧
      g.active "delay_bram" ∧ fieldMatches (g.field "delay_bram" "DelayLen") (d.length - 2) ∧
      g.active "pulse_ext" ∧ fieldMatches (g.field "pulse_ext" "pulse_len") d.length)

#check (stock_char_version_reuse : ∀ (c : Config) (site : Site) (a : Attempts),
    let xs := rawArgs c.raw
    let d : Dimensions := ⟨c.length, c.width, c.binaryPoint⟩
    let key := stateKey xs (bindings site.workspace d)
    let withVersion := fun n => initializeBlock "simple_bram_vacc" xs stockChildren
      { site with old := ⟨.text (String.singleton (Char.ofNat n)), some (site.hashcell key), some key⟩ } a
    let popup := typePair (getValue "arith_type" xs)
    (withVersion 3 = ([], .reused) ↔ intact site.before ∧
      formatMatches site.before "Constant" popup.1 d ∧
      formatMatches site.before "Adder" popup.2 d ∧ lengthsMatch site.before d) ∧
    withVersion 4 ≠ ([], .reused))

section
variable (c : Config) (r : RawConfig) (input : Nat → Sample) (newAcc : Nat → Bool)
variable (t s : Nat) (sample : Sample) (feedback : BitVec c.width)
variable (i : Nat) (hi : i < c.memorySize)

#check (resolve_success_exact r :
  (∃ c, resolve r = .ok c) ↔ 6 ≤ r.vecLen ∧ 1 ≤ r.nBits ∧ r.nBits ≤ 4096 ∧
    0 ≤ r.binPt ∧ r.binPt ≤ r.nBits)

#check (arbitrary_history c input newAcc t :
  (output c input newAcc t).dout = specification c input newAcc t)

#check (complete_contract c input newAcc : Contract c input newAcc)

#check (complete_identity_contract c input newAcc : IdentityContract c input newAcc)

#check (complete_physical_identity_contract c input newAcc :
  PhysicalIdentityContract c input newAcc)

#check ((complete_contract c input newAcc).identity : IdentityContract c input newAcc)

#check ((complete_contract c input newAcc).physicalIdentity :
  PhysicalIdentityContract c input newAcc)

#check (physical_complete_contract c input newAcc t :
  (physicalOutput c input newAcc t).dout = specification c input newAcc t ∧
    (physicalOutput c input newAcc t).valid = validSpec c.length newAcc t)

#check (physical_address_schedule c (fun _ => 0) input newAcc t :
  (physicalRun c (fun _ => 0) input newAcc t).data.address = t % c.memorySize)

#check pulse_wiring
#check gate_settings

#check (output_valid c input newAcc t :
  (output c input newAcc t).valid = validSpec c.length newAcc t)

#check (control_refinement c.length newAcc t :
  (controlRun c.length newAcc t).previous = previousInput newAcc t ∧
  (controlRun c.length newAcc t).armed = decide (0 < lastStart newAcc t) ∧
  (controlRun c.length newAcc t).count = min c.length (age newAcc t) ∧
  (controlRun c.length newAcc t).count ≤ c.length ∧
  valid c.length (controlRun c.length newAcc t) = validSpec c.length newAcc t)

#check (valid_iff_recent_edge c.length newAcc t :
  valid c.length (controlRun c.length newAcc t) = true ↔
    ∃ s, s < t ∧ risingEdge newAcc s = true ∧ t ≤ s + c.length)

example (quiet : ∀ j < t, newAcc j = false) :
    (output c input newAcc t).valid = false ∧ (physicalOutput c input newAcc t).valid = false :=
  cold_start_quiet c input newAcc t quiet

example (he : risingEdge newAcc s = true)
    (quiet : ∀ k, s < k → k ≤ s + t → risingEdge newAcc k = false) :
    (output c input newAcc (s + 1 + t)).valid = decide (t < c.length) := by
  simpa only [output, control_projection] using exact_edge_window c.length newAcc s t he quiet

#check (addWord_bits c sample feedback :
  addWord c sample feedback = BitVec.ofInt c.width (scaledInput c sample) + feedback)

#check (addWord_modular c sample feedback :
  ((addWord c sample feedback).toNat : Int) =
    (scaledInput c sample + decode c feedback) % (2 : Int) ^ c.width)

#check (contributors_nodup c newAcc t : (contributors c newAcc t).Nodup)

#check (contributors_ordered c newAcc t :
  (contributors c newAcc t).Pairwise (fun a b => a < b))

#check (identity_erasure c input newAcc t :
  eraseIdentity c input (identityRun c newAcc t) = run c input newAcc t)

#check (identity_output_exact c newAcc t :
  identityOutput c newAcc t = contributors c newAcc t)

#check (identity_nodup c newAcc t : (identityOutput c newAcc t).Nodup)

#check (identity_ordered c newAcc t :
  (identityOutput c newAcc t).Pairwise (fun a b => a < b))

#check (identity_first_delivery_order c newAcc s t :
  s ∈ identityOutput c newAcc (s + c.length) ∧
    t ∈ identityOutput c newAcc (t + c.length) ∧
    (s + c.length < t + c.length ↔ s < t))

#check (identity_first_occurrence c newAcc s :
  s ∈ identityOutput c newAcc (s + c.length) ∧
    ∀ t, t < s + c.length → s ∉ identityOutput c newAcc t)

#check (physical_identity_erasure c input newAcc t :
  erasePhysicalIdentity c input (physicalIdentityRun c newAcc t) =
    physicalRun c (fun _ => 0) input newAcc t)

#check (physical_identity_output_exact c newAcc t :
  physicalIdentityOutput c newAcc t = contributors c newAcc t)

#check (physical_identity_memory_events c newAcc t i hi :
  (physicalIdentityRun c newAcc t).data.memory
      (((physicalIdentityRun c newAcc t).data.address + i) % c.memorySize) =
    contributors c newAcc (t + (i + 2)))

#check (physical_identity_nodup c newAcc t :
  (physicalIdentityOutput c newAcc t).Nodup)

#check (physical_identity_ordered c newAcc t :
  (physicalIdentityOutput c newAcc t).Pairwise (fun a b => a < b))

#check (physical_identity_first_occurrence c newAcc s :
  s ∈ physicalIdentityOutput c newAcc (s + c.length) ∧
    ∀ t, t < s + c.length → s ∉ physicalIdentityOutput c newAcc t)

#check (first_delivery_order c s t : s + c.length < t + c.length ↔ s < t)

#check (input_is_delivered c newAcc t : t ∈ contributors c newAcc (t + c.length))

#check (productive_witness c t :
  (output c (unitInput c) alternatingInput (t + c.length)).valid = true ∧
    (output c (unitInput c) alternatingInput (t + c.length)).dout = 1 ∧
    contributors c alternatingInput (t + c.length) = [t])

variable (hd : c.binaryPoint < sample.binaryPoint)
#check (truncation_error_bound c sample hd :
  let denominator := (2 : Int) ^ (sample.binaryPoint - c.binaryPoint).toNat
  0 ≤ sample.code - denominator * scaledInput c sample ∧
    sample.code - denominator * scaledInput c sample < denominator)
end

end Casper.SimpleBramVacc.PublicClient
