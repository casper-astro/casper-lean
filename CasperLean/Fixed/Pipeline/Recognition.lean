import Std

namespace Casper.Fixed.Pipeline

/-- Match the complete, trimmed callback. Whitespace is allowed *between*
    terminals only. Quotes around the name belong to a single terminal. -/
def skipSpace (cs : List Char) :=
  cs.dropWhile fun c => c.isWhitespace || decide (c.toNat = 11) || decide (c.toNat = 12)

def consume : List String → List Char → Bool
  | [], cs => (skipSpace cs).isEmpty
  | w::ws, cs =>
    let t := skipSpace cs
    w.toList.isPrefixOf t && consume ws (t.drop w.toList.length)

def fits (ws : List String) (s : String) := consume ws s.toList

def legacyCall (s : String) : Bool :=
  [[], ["(",")"]].any fun parens =>
    [[], [";"]].any fun term =>
      fits (["pipeline_init","(","gcb"] ++ parens ++ [",","'latency'",",","latency",")"] ++ term) s

/-- Declarative grammar. After inter-token whitespace, the remaining text
    must be an exact terminal followed by a suffix spelling the rest. -/
def Spells : List String → List Char → Prop
  | [], cs => cs.dropWhile (fun c => decide (c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' ∨
      c.toNat = 11 ∨ c.toNat = 12)) = []
  | w::ws, cs => ∃ tail, cs.dropWhile (fun c => decide (c = ' ' ∨ c = '\t' ∨ c = '\r' ∨
      c = '\n' ∨ c.toNat = 11 ∨ c.toNat = 12)) = w.toList ++ tail ∧ Spells ws tail

theorem consume_iff (ws : List String) (cs : List Char) :
    consume ws cs = true ↔ Spells ws cs := by
  have whitespace (xs : List Char) : skipSpace xs =
      xs.dropWhile (fun c => decide (c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' ∨
        c.toNat = 11 ∨ c.toNat = 12)) := by
    simp [skipSpace, Char.isWhitespace, Bool.or_assoc]
  induction ws generalizing cs with
  | nil => simp [Spells,consume,whitespace]
  | cons w ws ih =>
    simp only [Spells,consume,whitespace,Bool.and_eq_true,List.isPrefixOf_iff_prefix,
      List.prefix_iff_exists_eq_append,ih]
    constructor
    · rintro ⟨⟨tail,eq⟩,h⟩
      rw [eq] at h
      exact ⟨tail,eq,by simpa using h⟩
    · rintro ⟨tail,eq,h⟩
      exact ⟨⟨tail,eq⟩,by rw [eq]; simpa using h⟩

theorem callback_language (s : String) :
    legacyCall s = true ↔
    Spells ["pipeline_init","(","gcb",",","'latency'",",","latency",")"] s.toList ∨
    Spells ["pipeline_init","(","gcb",",","'latency'",",","latency",")",";"] s.toList ∨
    Spells ["pipeline_init","(","gcb","(",")",",","'latency'",",","latency",")"] s.toList ∨
    Spells ["pipeline_init","(","gcb","(",")",",","'latency'",",","latency",")",";"] s.toList := by
  simp only [legacyCall,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,or_assoc,fits,consume_iff]
  rfl

set_option maxRecDepth 4096 in
theorem callback_examples :
    legacyCall "pipeline_init(gcb,'latency',latency)" = true ∧
    legacyCall " pipeline_init ( gcb, 'latency' , latency ) ; " = true ∧
    legacyCall "pipeline_init(gcb( ),'latency',latency)" = true ∧
    legacyCall "pipeline_init(gcb(),'latency',latency);" = true ∧
    legacyCall "pipeline_init(gcb,'latency',2*latency);" = false ∧
    legacyCall "%{\npipeline_init(gcb,'latency',latency);\n%}" = false ∧
    legacyCall "pipeline_init(gcb,'latency',csp_latency);" = false ∧
    legacyCall "pipeline_init(gcb,'latency',latency);x" = false := by decide

structure Signature where
  style : String
  evaluate : String
  init : String

structure Mask where
  status : String
  kind : String
  live : List (String × String)
  variables : String
  inspection : Except String Signature

def unlinked (m : Mask) : Except String Bool :=
  if m.status = "none" ∧ m.kind = "pipeline" ∧ m.live.map Prod.fst = ["latency"] ∧
      m.variables = "latency=@1;" then
    match m.inspection with
    | .error e => .error e
    | .ok p => .ok (decide (p.style = "edit") && decide (p.evaluate = "on") && legacyCall p.init)
  else .ok false

theorem unlinked_iff (m : Mask) :
    unlinked m = .ok true ↔ m.status = "none" ∧ m.kind = "pipeline" ∧
    m.live.map Prod.fst = ["latency"] ∧ m.variables = "latency=@1;" ∧
    ∃ p, m.inspection = .ok p ∧ p.style = "edit" ∧ p.evaluate = "on" ∧ legacyCall p.init = true := by
  cases h : m.inspection <;> simp [unlinked,h] <;> split <;> simp_all <;> grind

theorem inspection_failure (m : Mask) (e : String) :
    unlinked m = .error e ↔ m.status = "none" ∧ m.kind = "pipeline" ∧
    m.live.map Prod.fst = ["latency"] ∧ m.variables = "latency=@1;" ∧ m.inspection = .error e := by
  cases h : m.inspection <;> simp [unlinked,h] <;> split <;> simp_all <;> grind

/-- Reference, ancestor and saved source are collected before forwarding.
    Empty entries are ignored, conflicting evidence disqualifies a link. -/
def linked (paths : List String) : Bool :=
  paths.any (fun s => !s.isEmpty) && paths.all (fun s =>
    s.isEmpty || s == "casper_library/Delays/pipeline" || s == "casper_library_delays/pipeline")

theorem linked_iff (paths : List String) :
    linked paths = true ↔ (∃ s ∈ paths, s ≠ "") ∧
      ∀ s ∈ paths, s = "" ∨ s = "casper_library/Delays/pipeline" ∨
        s = "casper_library_delays/pipeline" := by
  simp [linked,or_assoc]

def identify (m : Mask) (paths : List String) : Except String Bool :=
  if m.status = "none" then unlinked m else .ok (linked paths)

theorem identify_unlinked (m : Mask) (paths : List String) (h : m.status = "none") :
    identify m paths = unlinked m := by simp [identify,h]

theorem identify_linked (m : Mask) (paths : List String) (h : m.status ≠ "none") :
    identify m paths = .ok (linked paths) := by simp [identify,h]

end Casper.Fixed.Pipeline
