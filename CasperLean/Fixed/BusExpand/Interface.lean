import CasperLean.Fixed.BusExpand.Contract

namespace Casper.Fixed.BusExpand

/-- For each evaluated representation of the numeric inputs (including columns
and signed and unsigned integer classes), the first elements and the exact
count determine the equal drawing. Unread tails may contain arbitrary values. -/
theorem equal_mask (args : Args) (n : Nat) (hn : 0 < n) (l : Lane) (hl : l.Valid)
    (ws bs ks : List Scalar) (c : Class) (d : Shape) (hc : c ≠ .logical) (hd : d ≠ .emptyMatrix)
    (mode : getVar args "mode" = some (.text "divisions of equal size"))
    (count : getVar args "outputNum" = some (.array c d [.int n]))
    (width : numeric (getVar args "outputWidth") = some (.int l.width::ws))
    (point : numeric (getVar args "outputBinaryPt") = some (.int l.bp::bs))
    (kind : numeric (getVar args "outputArithmeticType") = some (.int l.kind.code::ks)) :
    normalize args =
      if (n < countLimit c ∧ n < 2^53) ∧ n * l.width ≤ maxBits
      then some (List.replicate n l) else none := by
  by_cases h : n < countLimit c ∧ n < 2^53 <;>
    simp [normalize, mode, count, count_domain c d n hd hc, h, width, point, kind, equal_all n l hn hl]

/-- Both metadata expansions must be valid MATLAB multiplications.
The outputNum argument is ignored even for an empty list. -/
theorem arbitrary_mask (args : Args) (ls : List Lane) (h : ∀ l ∈ ls, l.Valid)
    (bs ks : List Scalar)
    (mode : getVar args "mode" = some (.text "divisions of arbitrary size"))
    (width : numeric (getVar args "outputWidth") = some (ls.map fun l => .int l.width))
    (point : numeric (getVar args "outputBinaryPt") = some bs)
    (kind : numeric (getVar args "outputArithmeticType") = some ks)
    (hb : broadcast ls.length bs = some (ls.map fun l => .int l.bp))
    (hk : broadcast ls.length ks = some (ls.map fun l => .int l.kind.code)) :
    normalize args = if arbitraryOK args ls.length then
      (if total ls ≤ maxBits then some ls else none) else none := by
  simp [normalize, arbitrary, mode, width, point, kind, hb, hk, divisions_all ls 0 h (Nat.zero_le _)]

/-- Connect the typed count guard to the actual suffix in the drawn layout.
The one-based iteration index is pre.length + 1. -/
theorem typed_position (pre post : List Lane) (l : Lane) (hk : l.kept = true)
    (c : Class) (d : Shape)
    (h : typedCount (some (.array c d [.int (pre ++ l::post).length])) =
      some [.int (pre ++ l::post).length]) :
    (pre ++ l::post).length + 1 ≤ countLimit c ∧
    (c.integer = true → integerBlock c (pre ++ l::post).length (pre.length+1) = post.length+1) ∧
    (layout (pre ++ l::post))[retained pre]? =
      some ⟨l,post.length+1,retained pre+1,total pre⟩ := by
  have he := count_exact c d _ (pre.length+1) h
  refine ⟨he.1, fun hi => ?_, original_position pre post l hk⟩
  rw [he.2.2 hi, List.length_append, List.length_cons]
  omega

theorem rejected_before_reuse (a : Args) (e : Environment) (old : State)
    (h : normalize a = none) : prepare e a old = ⟨.rejected,old,[],none⟩ :=
  validation_first _ _ _ (Or.inr (Or.inl (by simp [resolve, h])))

theorem vector_class (c : Class) (hc : c ≠ .logical) (xs : List Scalar) :
    numeric (some (.array c .column xs)) = some xs ∧
    numeric (some (.array c .row xs)) = some xs := by
  cases c <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem column_layout (c : Class) (x : Scalar) (xs : List Scalar) :
    toExpr (.array c .column (x::xs)) =
      .matrix c .column ((x::xs).map (literal (wide c (x::xs)))) ∧
    toExpr (.array c .column []) = .reshapeEmpty c .column := by
  exact ⟨rfl,rfl⟩

theorem long_field (size : Expr → Nat) (a : Args) (k : String) (v : Value)
    (h : getVar a k = some v) :
    backpopulate size a k =
      some (if 100 < size (toExpr v) then .field k else toExpr v) := by
  simp [backpopulate, h]

theorem ranks (ls : List Lane) (a p : Nat) :
    (layoutFrom a p ls).map Slot.rank = List.range' p (retained ls) := by
  induction ls generalizing a p with
  | nil => rfl
  | cons l ls ih =>
    cases hk : l.kept <;> simp [layoutFrom, hk, ih, retained, List.range'_succ]

theorem port_sequence (c : Config) (h : Legal c.lanes) (v : Sample) :
    (cycle (draw c) v).filterMap (fun e => match e.1 with
      | .model p => some p | .workspace _ => none) =
      if c.switches.model then List.range' 1 (retained c.lanes) else [] := by
  have hg : (cycle (draw c) v) = expected c v := by
    -- The ordered port projection is structural, even if an interval is short.
    exact cycle_exact c h v
  rw [hg, expected, List.filterMap_flatMap]
  have flat (xs : List Slot) : xs.flatMap (fun x => [x.rank]) = xs.map Slot.rank := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  cases hm : c.switches.model <;> cases hl : c.switches.log <;>
    simp [emit, hm, hl, layout, flat, ranks]

theorem output_slot (pre post : List Lane) (l : Lane) (s : Switches)
    (legal : Legal (pre ++ l::post)) (hk : l.kept = true) (input : Nat → Sample) (t : Nat) :
    let x : Slot := ⟨l,post.length+1,retained pre+1,total pre⟩
    let events := run (draw ⟨pre ++ l::post,s⟩) input t
    let sample := field x (input t)
    (s.model = true → (.model (retained pre+1),sample) ∈ events) ∧
    (s.log = true → (.workspace (s.stem ++ "_" ++ toString (post.length+1)),sample) ∈ events) := by
  dsimp only
  rw [all_histories _ legal]
  have hx := List.mem_of_getElem? (original_position pre post l hk)
  constructor
  · intro hm
    apply List.mem_flatMap.mpr
    exact ⟨_,hx,by simp [emit,hm]⟩
  · intro hl
    apply List.mem_flatMap.mpr
    exact ⟨_,hx,by simp [emit,hl]⟩

theorem format_cases (w : Nat) (b : Int) :
    format ⟨w,b,.unsigned⟩ = "uf" ++ toString w ++ "." ++ toString b ∧
    format ⟨w,b,.signed⟩ = "f" ++ toString w ++ "." ++ toString b ∧
    format ⟨w,b,.discard⟩ = "X" ∧ format ⟨1,0,.boolean⟩ = "b" := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The two revision parameters belong to the leading cell even when all
individual mask arguments are specified. -/
theorem revision_key (a : Args) :
    findKey "block_version" (key a).cell = some (scalar 1) ∧
    findKey "draw_version" (key a).cell = some (scalar 3) := by
  exact ⟨rfl,rfl⟩

theorem earlier_defaults_miss (hash : Hash) (a b prior : Args) (h : prior ≠ defaults) :
    sameExact hash {save hash false a with snapshot := some ⟨prior,a⟩} b = false := by
  exact collision_miss _ _ _ (by simp [key,h])

/-- Complete enabled-mask switch behavior after normalization. An invalid
prefix is an error precisely when the workspace path is requested. -/
theorem resolved_switches (v : String → Bool) (a : Args) (ls : List Lane) (s : Switches)
    (hn : normalize a = some ls)
    (hl : getVar a "outputToWorkspace" = some (onOff s.log))
    (hm : getVar a "outputToModelAsWell" = some (onOff s.alsoModel))
    (hf : getVar a "show_format" = some (onOff s.showFormat))
    (hp : getVar a "variablePrefix" = some (.text s.stem)) :
    resolve v a = if s.log && !v s.stem then none else some ⟨ls,s⟩ := by
  rcases s with ⟨l,m,p,f⟩
  cases l <;> cases m <;> cases f <;> simp [resolve,hn,hl,hm,hf,hp,onOff]

/-- The aggregate remains unchanged when only the annotation switch changes.
The ordered raw key still tracks this switch. -/
theorem show_format_data (ls : List Lane) (s : Switches) (b : Bool) :
    draw ⟨ls,{s with showFormat := b}⟩ = draw ⟨ls,s⟩ := by
  rfl

end Casper.Fixed.BusExpand
