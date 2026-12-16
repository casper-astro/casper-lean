import CasperLean.Candidates

namespace Casper.Fixed.DelayComplex.Client

-- The public mask, guide and MATLAB defaults are three different inventories.
example (d n bp b l : Value) :
    guide.map Prod.snd = (callback d n bp b l).map Prod.fst :=
  (guide_alignment d n bp b l).2.2.1

example : seed = [("delay", .num .double 6), ("n_bits", .num .double 18),
    ("bin_pt", .num .double 17), ("use_bram", .num .double 1),
    ("bram_latency", .num .double 3)] := saved_mask.2

example : get "delay" [] = .other "double" [1,1] [] ∧ get "n_bits" [] = .num .double 18 ∧
    get "bin_pt" [] = .num .double 17 ∧ get "use_bram" [] = .num .double 0 ∧
    get "bram_latency" [] = .num .double 2 ∧ get "block_version" [] = .num .double 3 :=
  defaults_exact.2

example (n : Nat) : resolve [("delay", .num .double n)] = .draw ⟨n,18,17,false,0⟩ :=
  (fallback_resolved n).1

example : resolve [("delay", .num .uint16 9), ("use_bram", .logical true)] =
    .draw ⟨9,18,17,true,2⟩ := by decide

example : resolve (callback (.num .uint16 8) (.num .double 9) (.num .double (-2))
    (.num .single 1) (.num .uint8 2)) = .draw ⟨8,9,-2,true,2⟩ := by decide

example : resolve (callback (.logical false) (.num .double 18) (.num .double 17)
    (.logical true) (.other "double" [1,1] [])) = .draw ⟨0,18,17,true,0⟩ := by decide

-- Unsupported formats take precedence even when the selected geometry is invalid.
example : resolve (callback (.num .double 1) (.num .int8 (-1)) (.num .double 0)
    (.logical true) (.num .double 2)) = .external :=
  negative_width_external _ _ _ _ _ _ (by decide)

example : resolve (callback (.num .double 6) (.num .double 18) (.num .double 17)
    (.other "double" [1,1] []) (.num .double 3)) = .external :=
  nan_selector_external _ _ _ _

example : resolve [("bin_pt", .text "invalid")] = .external :=
  format_external _ (.inr (.inl rfl))

example : integer (.logical true) = some 1 :=
  (integer_iff _ _).mpr (.inr (.inr ⟨rfl,rfl⟩))

example : resolve [("use_bram", .logical false)] = .external ∧
    resolve [("use_bram", .logical true)] = .reject := by decide

example : resolve [("delay", .num .double 3), ("use_bram", .num .int8 (-1))] = .reject := by
  rw [scalar_resolved _ 18 17 (-1) rfl rfl rfl]
  decide

example (l : Value) :
    resolve [("delay", .num .uint8 6), ("bram_latency", l)] = .draw ⟨6,18,17,false,0⟩ := rfl

example : resolve [("delay", .num .double 6), ("use_bram", .logical true),
    ("bram_latency", .other "double" [1,1] [])] = .reject := by decide

example (v w : Value) :
    get "delay" [("bin_pt", .text "delay"), ("delay", v), ("delay", w)] = v :=
  get_first "delay" v [("bin_pt", .text "delay")] [("delay", w)] (by simp)

example (a b : Args) (p q : Config) (s : State)
    (ha : resolve a = .draw p) (hb : resolve b = .draw q) (hne : a ≠ b) :
    let h : Hash := fun _ => 0
    let saved := redraw h false a p s
    init h false "delay_complex" b saved none = (.saved,redraw h false b q saved) :=
  (next_edit (fun _ => 0) a b p q s ha hb).2 hne

example (h : Hash) (a : Args) (p : Config) (s : State) :
    (redraw h true a p s).linked = s.linked ∧ (redraw h false a p s).linked = false :=
  library_link h a p s

-- A constant digest separates the typed snapshot guard from the hash guard.
example (a : Args) (p : Config) :
    cached (fun _ => 0) (save (fun _ => 0) false (key a p)) a p = true :=
  (save_roundtrip _ false a a p p).mpr ⟨rfl,rfl,rfl⟩

example (a b : Args) (p : Config) (hne : a ≠ b) :
    cached (fun _ => 0) (save (fun _ => 0) false (key a p)) b p = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  exact hne ((save_roundtrip _ _ _ _ _ _).mp hc).2.1

example (a : Args) (p : Config) :
    cached (fun _ => 0) (save (fun _ => 0) true (key a p)) a p = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  exact Bool.noConfusion ((save_roundtrip _ _ _ _ _ _).mp hc).1

example : sameStateExact (fun _ => 0)
    ⟨some 3,some 0,some [("delay",.num .double 6)],some [("delay",.num .single 6)],true⟩
    [("delay",.num .double 6)] = false := by decide

-- Only the last-written timing field uses MATLAB isequal. The snapshot stays typed.
example (h : Hash) (a : Args) (b : Bool) :
    let p : Config := ⟨0,18,17,b,0⟩
    let s := save h false (key a p)
    cached h { s with parameters := some [("exact_bram_timing", .num .uint8 0)] } a p = true ∧
    cached h { s with parameters := some [("exact_bram_timing", .logical false)] } a p = true :=
  zero_timing_hit h a 18 17 b .uint8

example (h : Hash) (a : Args) (b : Bool) :
    let p : Config := ⟨0,18,17,b,0⟩
    let s := save h false (key a p)
    cached h { s with parameters := some [("exact_bram_timing", .num .uint8 1)] } a p = false ∧
    cached h { s with parameters := some [("exact_bram_timing", .other "double" [1,1] [])] }
      a p = false :=
  zero_timing_miss h a 18 17 b .uint8 1 (by decide)

example : timingEqual (.other "double" [1,1] []) (.other "double" [1,1] []) = false :=
  (nan_timing_miss _).1

example : timingEqual (.logical true) (.num .single 1) = true :=
  (timing_scalar_iff _ _ 1 rfl).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩)))

example : timingEqual (.timing 6 3 .uint8) (.timing 6 3 .double) = true :=
  (timing_row_iff _ _ _ _).mpr (.inl ⟨.uint8,rfl⟩)

-- The char row 'OK' compares equal to double [79 75]. MATLAB string "OK" misses.
example (h : Hash) :
    let a := callback (.num .double 79) (.num .double 18) (.num .double 17)
      (.num .double 1) (.num .double 75)
    let p : Config := ⟨79,18,17,true,75⟩
    let field := fun v => { save h false (key a p) with
      parameters := some (key a p ++ [("exact_bram_timing", v)]) }
    resolve a = .draw p ∧ Legal p ∧
    cached h (field (.text "OK")) a p = true ∧
    cached h (field (.other "char" [1,2] [79,75])) a p = true ∧
    cached h (field (.other "string" [1,1] [79,75])) a p = false ∧
    cached h (field (.text "NO")) a p = false ∧
    cached h (field (.other "char" [2,1] [79,75])) a p = false :=
  ok_timing_cache h

example (h : Hash) (s : State) :
    let a := callback (.num .double 79) (.num .double 18) (.num .double 17)
      (.num .double 1) (.num .double 75)
    let k := key a ⟨79,18,17,true,75⟩
    let state := { s with cache := { save h false k with
      parameters := some (k ++ [("exact_bram_timing", .text "OK")]) } }
    init h false "delay_complex" a state none = (.hit,state) :=
  hit_retains h false _ ⟨79,18,17,true,75⟩ _ none (ok_timing_cache h).1
    (ok_timing_cache h).2.2.1

example (h : Hash) :
    let a : Args := [("exact_bram_timing", .timing 79 75)]
    let ps : Args := [("exact_bram_timing", .text "OK")]
    let saved := { save h false a with parameters := some ps }
    sameStateExact h saved a = false ∧
    sameBram h { saved with snapshot := some ps } a (.timing 79 75) = false :=
  char_snapshot_strict h

example : timingEqual (.text "A") (.num .uint8 65) = true :=
  (char_timing "A" .uint8 65 0 false).1.mpr rfl

example : timingEqual (.timing 79 75) (.text "OK") = true := by
  rw [timing_symmetric]
  exact (char_timing "OK" .double 79 75 true).2.2.mpr rfl

example : utf16 "😀" = [55357,56832] := by rw [utf16_units]; decide

example : timingEqual (.text "😀") (.timing 55357 56832) = true ∧
    timingEqual (.text "😀") (.num .double 128512) = false ∧
    timingEqual (.text "\x00") (.logical false) = true ∧
    timingEqual (.logical true) (.text "\x01") = true ∧
    timingEqual (.other "logical" [1,2] [1,0]) (.timing 1 0) = true ∧
    timingEqual (.other "char" [1,1] [65536]) (.num .double 65536) = false ∧
    timingEqual (.other "string" [1,2] [79,75]) (.timing 79 75) = false ∧
    timingEqual (.other "cell" [1,2] [79,75]) (.timing 79 75) = false ∧
    timingEqual (.other "struct" [1,2] [79,75]) (.timing 79 75) = false := by decide

example : timingEqual (.typedTiming 6 3 .double .double .single)
    (.typedTiming 6 3 .double .double) = true :=
  (timing_cell_iff _ _ _ _ _ _).mpr ⟨.single,rfl⟩

example : timingEqual (.typedTiming 6 3 .single .double)
    (.typedTiming 6 3 .double .double) = false ∧
    timingEqual (.timing 6 2) (.timing 6 3) = false ∧
    timingEqual (.timing 6 3) (.typedTiming 6 3 .double .double) = false := by decide

example (h : Hash) :
    let a : Args := [("exact_bram_timing", .num .double 0)]
    let ps : Args := [("exact_bram_timing", .num .uint8 0)]
    let s := { save h false a with parameters := some ps }
    sameBram h s a (.num .double 0) = true ∧ sameStateExact h s a = false ∧
    sameBram h { s with snapshot := some ps } a (.num .double 0) = false :=
  typed_guards h .uint8 (by decide)

example (h : Hash) (a : Args) :
    let s := save h false (key a ⟨6,18,17,true,3⟩)
    cached h { s with parameters := some [("exact_bram_timing", .num .double 0),
      ("exact_bram_timing", .timing 6 3 .uint16)] } a ⟨6,18,17,true,3⟩ = true :=
  (same_bram_iff _ _ _ _).mpr ⟨rfl,rfl,rfl,_,_,rfl,rfl,rfl⟩

example (h : Hash) (s : State) (lib : Bool) (f : Option State) :
    init h lib "delay_complex" (callback (.num .uint16 3) (.num .double 18)
      (.num .double 17) (.num .double 1) (.num .uint8 2)) s f = (.rejected,s) :=
  invalid_ring_preserved h lib s f 18 3 2 17 .uint16 .uint8 (by decide) (by decide)

example (h : Hash) (s : State) (lib : Bool) (a : Args) (p : Config)
    (hr : resolve a = .draw p) (hc : cached h s.cache a p = true) :
    init h lib "delay_complex" a s none = (.hit,s) := hit_retains _ _ _ _ _ _ hr hc

example (h : Hash) (s : State) (lib : Bool) (a : Args) (p : Config)
    (hr : resolve a = .draw p) (hc : cached h s.cache a p = false) :
    init h lib "delay_complex" a s none = (.saved, redraw h lib a p s) :=
  miss_redraw _ _ _ _ _ hr hc

example (k : Nat) : width (2^k) = max 2 k ∧ width (2^k+1) = max 2 (k+1) :=
  ⟨width_power k,width_above k⟩

example : valid (2^53) (2^53-2) = true ∧ count (2^53) (2^53-2) = 2 ∧
    valid (2^53+1) 1 = false ∧ width (2^52+1) = 53 := upper_boundary

example (l : Nat) (hl : 1 ≤ l) (hd : l+2 ≤ 2^53) :
    valid (l+2) l = true ∧ count (l+2) l = 2 ∧ valid (l+1) l = false :=
  two_addresses _ hl hd

example (l t : Nat) (hl : 1 ≤ l) (hd : l+2 ≤ 2^53) (io : Ports) (x : Input) :
    let p : Config := ⟨l+2,8,7,true,l⟩
    run (drawing p io (core p true) (core p false)) x (t+(l+2)) =
      some ⟨16, (x t).payload / 2^((x t).bits-8) % 256 * 256 + (x t).payload % 256⟩ :=
  (exact_ring_run l 8 7 io true false hl hd x t).2.2

example (b : Bool) (l : Value) (s : State) (x : Input) (t : Nat) :
    let a := callback (.num .double 0) (.num .double 4) (.num .double 3) (.logical b) l
    let result := init (fun _ => 0) false "delay_complex" a {s with cache := empty} none
    run result.2.diagram x t =
      some ⟨8, (x t).payload / 2^((x t).bits-4) % 16 * 16 + (x t).payload % 16⟩ :=
  (two_mode_bypass b l 4 3 (fun _ => 0) false s x t).2.2.2

example (p : Config) (hp : Legal p) (s : State) (hs : Ready p s) (x : Input)
    (t : Nat) (ht : t < p.depth) :
    run s.diagram x t = some ⟨p.bits+p.bits,0⟩ := startup _ hp _ hs _ _ ht

example (p : Config) (hp : Legal p) (s : State) (hs : Ready p s) (x : Input)
    (t : Nat) (ht : p.depth ≤ t) (hw : (x (t-p.depth)).bits = p.bits+p.bits)
    (hv : (x (t-p.depth)).payload < 2^(p.bits+p.bits)) :
    run s.diagram x t = some (x (t-p.depth)) := packed_delay _ hp _ hs _ _ ht hw hv

example (h : Hash) (lib : Bool) (a : Args) (p : Config) (s : State)
    (hr : resolve a = .draw p) (hit : cached h s.cache a p = true → Ready p s)
    (miss : cached h s.cache a p = false → Coherent h a p s.re ∧ Coherent h a p s.im)
    (x : Input) (t : Nat) :
    run (init h lib "delay_complex" a s none).2.diagram x t =
      some ⟨p.bits+p.bits, if t < p.depth then 0 else
        (x (t-p.depth)).payload / 2^((x (t-p.depth)).bits-p.bits) % 2^p.bits * 2^p.bits +
        (x (t-p.depth)).payload % 2^p.bits⟩ :=
  complete _ _ _ _ _ hr hit miss x t

example :
    let p : Config := ⟨1,2,-1,false,0⟩
    let g := drawing p ⟨"In1","Out1"⟩ (core p false) (core p false)
    let x : Input := fun s => ⟨4,9+s⟩
    run g x 0 = some ⟨4,0⟩ ∧ run g x 1 = some ⟨4,9⟩ ∧ run g x 2 = some ⟨4,10⟩ :=
  nonidentity

end Casper.Fixed.DelayComplex.Client

#check Casper.Fixed.DelayComplex.templates
#check Casper.Fixed.DelayComplex.natural_iff
#check Casper.Fixed.DelayComplex.callback_resolved
#check Casper.Fixed.DelayComplex.configuration_coverage
#check Casper.Fixed.DelayComplex.zero_dispatch
#check Casper.Fixed.DelayComplex.slr_dispatch
#check Casper.Fixed.DelayComplex.bram_dispatch
#check Casper.Fixed.DelayComplex.invalid_depth
#check Casper.Fixed.DelayComplex.invalid_latency
#check Casper.Fixed.DelayComplex.valid_iff
#check Casper.Fixed.DelayComplex.count_exact
#check Casper.Fixed.DelayComplex.width_minimal
#check Casper.Fixed.DelayComplex.above_power_core
#check Casper.Fixed.DelayComplex.address_safe
#check Casper.Fixed.DelayComplex.ring_read
#check Casper.Fixed.DelayComplex.ram_delay
#check Casper.Fixed.DelayComplex.snapshot_iff
#check Casper.Fixed.DelayComplex.exact_iff
#check Casper.Fixed.DelayComplex.key_exact
#check Casper.Fixed.DelayComplex.cache_iff
#check Casper.Fixed.DelayComplex.collision_miss
#check Casper.Fixed.DelayComplex.typed_change
#check Casper.Fixed.DelayComplex.save_exact
#check Casper.Fixed.DelayComplex.bram_settings
#check Casper.Fixed.DelayComplex.slr_settings
#check Casper.Fixed.DelayComplex.choices
#check Casper.Fixed.DelayComplex.bram_action
#check Casper.Fixed.DelayComplex.slr_action
#check Casper.Fixed.DelayComplex.clear_child
#check Casper.Fixed.DelayComplex.new_child
#check Casper.Fixed.DelayComplex.retained_child
#check Casper.Fixed.DelayComplex.bram_core
#check Casper.Fixed.DelayComplex.slr_core
#check Casper.Fixed.DelayComplex.core_delay
#check Casper.Fixed.DelayComplex.bypass_graph
#check Casper.Fixed.DelayComplex.positive_graph
#check Casper.Fixed.DelayComplex.independent_paths
#check Casper.Fixed.DelayComplex.cycle
#check Casper.Fixed.DelayComplex.mask_first
#check Casper.Fixed.DelayComplex.rejected_unchanged
#check Casper.Fixed.DelayComplex.retry
#check Casper.Fixed.DelayComplex.redraw_exact
#check Casper.Fixed.DelayComplex.bypass_redraw
#check Casper.Fixed.DelayComplex.delivered
#check Casper.Fixed.DelayComplex.fresh
#check Casper.Fixed.DelayComplex.bypass_now
#check Casper.Fixed.DelayComplex.numerical
#check Casper.Fixed.DelayComplex.productive
