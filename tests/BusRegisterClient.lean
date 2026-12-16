import CasperLean.Certified
import CasperLean.Candidates

open Casper.HW Casper.HW.Netlist Casper.Blocks
open Casper.Blocks.BusRegister

/- A downstream client uses the public import, not internal per-file imports. -/
example (p : BusRegisterP) (ins : Outputs) (T : ℕ) :
    (busRegister p).map (fun nl => nl.run ins T)=
      resolvedContract (widths p) p.reset p.enable p.misc ins T :=
  integer_mask_contract p ins T

example (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (r e m : Bool) (ins : Outputs) (T : ℕ) :
    (drawing ws r e m).run ins T=specStreams ws r e m ins T :=
  drawing_run_contract ws hn hw r e m ins T

example (r e m : Bool) :
    busRegisterResolved [-1,8] r e m=.error "bus_register_init: invalid n_bits" :=
  busRegisterResolved_error _ _ _ _ ⟨-1,by simp,by decide⟩

example : busRegister busRegisterMaskDefault=.ok BusRegister.empty :=
  busRegister_defaults.1

example (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (r e m : Bool) (ins : Outputs) (T t : ℕ) (ht : t≤T)
    (hl : ∀ q<ws.length,laneLive ws r e ins q t=true) :
    ∃ y,(((drawing ws r e m).run ins T)[0]?.bind (·[t]?)).getD none=some y ∧
      y.ty={w:=ws.sum} ∧ y.bits<2^ws.sum := by
  have h := run_values ws hn hw r e m ins T t ht hl
  exact ⟨_,h.1,h.2.1,h.2.2.1⟩

example (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ)
    (hl : laneLive ws r e ins q t=true) (hs : laneSupplied ws r e ins q t=true)
    (hr : resetAt ws.length r ins q t=true) :
    laneOrigin ws.length r e ins q (t+1)=.resetAt t :=
  (lane_reset_priority ws r e ins q t hl hs hr).2

example (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (r e m : Bool) (T : ℕ) (hT : 1≤T) :
    ∃ ins : Outputs,
      (∀ source∈ins, source.size=T+1 ∧
        ∀ t≤T, ∃ v, source[t]?.getD none=some v ∧ v.bits<2^v.ty.w) ∧
      sample ((drawing ws r e m).run ins T) 1 1=some ⟨{w:=ws.sum},1⟩ :=
  productive_environment ws hn hw r e m T hT

/- Actual public delivery and its operational capture identity are used together. -/
example (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (r e m : Bool) (x : ℕ → ℕ) (misc : ℕ → TV) (T t : ℕ) (ht : t+1≤T) :
    sample ((drawing ws r e m).run (serviceInputs ws r e m x misc T) T) 1 (t+1)=
        some ⟨{w:=ws.sum},x t % 2^ws.sum⟩ ∧
    ∀ q<ws.length,
      laneAnnotated ws r e (serviceInputs ws r e m x misc T) q (t+1)=
        some (⟨{w:=ws.getD q 0},Casper.field ws (x t) q⟩,
          BusRegisterHistory.Origin.loadedAt t) :=
  service_causal_progress ws hn hw r e m x misc T t ht

example (h : Mask.Hash) (s : Mask.Cache) (a : Mask.Args)
    (diff : s.snapshot.map (Mask.view true) ≠ some (Mask.view true (Mask.key a))) :
    Mask.sameState h s a = false ∧ Mask.sameStateExact h s a = false :=
  Mask.collision_refused h s a diff

example (k : Mask.Class) (xs : List Mask.Number) (r e c m : Bool) :
    Mask.evaluate ⟨.array k xs.length 1 xs,r,e,c,m⟩ =
      Mask.evaluate ⟨.array k 1 xs.length xs,r,e,c,m⟩ :=
  (Mask.row_column k xs r e c m).2.1

example (r e m : Bool) :
    busRegisterResolved [9007199254740992,1] r e m =
      .error "Total bus width exceeds the exact integer range for Slice offsets" :=
  rejected_child _ _ _ _ (by decide) (by decide)

example (re im : Mask.Component) :
    Mask.components ⟨re,some im⟩ = (re,im) ∧ Mask.components ⟨re,none⟩ = (re,.finite 0) :=
  Mask.components_exact re im

example (h : Mask.Hash) (s : Mask.Cache) (a : Mask.Args) :
    let z := Mask.Value.array .double 1 1 [⟨.finite 3,some (.finite 1)⟩]
    let w := Mask.Value.array .double 1 1 [⟨.finite 3,some (.finite 0)⟩]
    Mask.isequal z (Mask.scalar 3) = false ∧
    Mask.sameState h {s with version := some z} a = false ∧
    Mask.sameStateExact h {s with version := some z} a = false ∧
    Mask.isequal w (Mask.scalar 3) = true ∧
    Mask.sameState h {Mask.save h false a with version := some w} a = true := by
  obtain ⟨hz,_,_,miss,exactMiss,hw,_,_,hit⟩ := Mask.complex_version h s a
  exact ⟨hz,miss,exactMiss,hw,hit⟩

example (n : ℕ) (h : n ≤ 2^53) : Mask.doubleInt n = n :=
  (Mask.doubleInt_exact n).mpr (.inl h)

example (n : ℕ) (h : 2^(n.log2 - 52) ∣ n) : Mask.doubleInt n = n :=
  (Mask.doubleInt_exact n).mpr (.inr h)

example (r e m : Bool) :
    let col := Mask.readMask (Mask.callback (.array .double 2 1 [Mask.number 1,Mask.number 3]) r e false m)
    let bit := Mask.readMask (Mask.callback (.array .logical 1 1 [Mask.number 1]) r e true m)
    Mask.effective col = some [1,3] ∧ Mask.evaluate col = .ok (drawing [1,3] r e m) ∧
    Mask.effective bit = some [2] ∧ Mask.evaluate bit = .ok (drawing [2] r e m) :=
  Mask.unit_widths r e m

example (u v : ℕ) (x : Mask.Value) (xs : List Mask.Value) (r e c m : Bool) :
    Mask.normalize (.cell u v (x :: xs)) = none ∧
    Mask.evaluate (Mask.readMask (Mask.callback (.cell u v (x :: xs)) r e c m)) =
      .error "bus_register_init: invalid n_bits" :=
  Mask.nonempty_cell u v x xs r e c m

example (env : Mask.Environment) (s : Mask.Cache) (old : Netlist Node) (x : Mask.Value)
    (hm : env.mask = "bus_register")
    (miss : Mask.sameState env.hash s
      (Mask.parent (Mask.callback (.cell 1 1 [x]) false false false false)) = false) :
    Mask.init env s old (Mask.callback (.cell 1 1 [x]) false false false false) =
      ⟨s,[.invalid],some old,[]⟩ :=
  Mask.nonempty_cell_invalid env s old 1 1 x [] false false false false hm miss

example (k : Mask.Class) (x : Mask.Number) :
    Mask.isEmpty (.array k 0 0 []) = true ∧ Mask.isEmpty (.array k 0 2 []) = true ∧
    Mask.isEmpty (.array k 2 0 []) = true ∧ Mask.isEmpty (.array k 1 1 [x]) = false :=
  Mask.empty_shapes k x

example (env : Mask.Environment) (s : Mask.Cache) (old : Netlist Node)
    (hm : env.mask = "bus_register") (bad : env.emptyOK = false)
    (k : Mask.Class) (u v : ℕ) (xs : List Mask.Number) (shape : u*v = xs.length)
    (zero : 0 ∈ [u,v]) (r e c m : Bool) :
    Mask.init env s old (Mask.callback (.array k u v xs) r e c m) =
      ⟨s,[.evaluationError],some old,[]⟩ :=
  Mask.empty_expression_error env s old _ r e c m hm bad
    ((Mask.isEmpty_array k u v xs shape).mpr zero)

example (u v : ℕ) (xs : List Mask.Value) (shape : u*v = xs.length) :
    Mask.isEmpty (.cell u v xs) = true ↔ 0 ∈ [u,v] :=
  Mask.isEmpty_cell u v xs shape
