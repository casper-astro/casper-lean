import CasperLean.Core.Ports
import CasperLean.Blocks.HilbertFamilyGraph
import CasperLean.Blocks.HilbertFamilyResolved

/-! Mode dispatch, productive witnesses, and joint provenance for all public
data and misc outputs of the resolved component circuit. -/
namespace Casper.Blocks.HilbertFamily

def Component : Mode → Type
  | .fixed => Int
  | .single => Float.Value
  | .custom => Float.Value

def evalMode : (mode : Mode) → (c : Config) →
    History (Frame (Component mode) c.lanes) → Nat → Option (Outputs (Component mode) c.lanes)
  | .fixed, c, x, t => evalFixed c x t
  | .single, c, x, t => evalFloat c x t
  | .custom, c, x, t => evalFloat c x t

/-- Actual public evaluator. Numeric input/output types follow the configured
mode; the misc channel has its own arbitrary type and presence history. -/
def run (c : Config) (x : History (Frame (Component c.mode) c.lanes))
    (misc : History α) (t : Nat) : Option (Outputs (Component c.mode) c.lanes) × Option α :=
  (evalMode c.mode c x t, sideband c misc t)

/-- Mode dispatch into the actual source-named wire interpreter. -/
def graphEvalMode : (mode : Mode) → (c : Config) →
    History (Frame (Component mode) c.lanes) → Nat → Option (Outputs (Component mode) c.lanes)
  | .fixed, c, x, t => Graph.fixedHistory c x t
  | .single, c, x, t => Graph.floatHistory c x t
  | .custom, c, x, t => Graph.floatHistory c x t

/-- Both public data and misc outputs interpreted through the represented graph. -/
def runGraph (c : Config) (x : History (Frame (Component c.mode) c.lanes))
    (misc : History α) (t : Nat) : Option (Outputs (Component c.mode) c.lanes) × Option α :=
  (graphEvalMode c.mode c x t, Graph.miscHistory c misc t)

theorem graph_execution_bridge (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame (Component c.mode) c.lanes)) (m : History α) (t : Nat) :
    runGraph c x m t = run c x m t := by
  unfold runGraph run
  apply Prod.ext
  · rcases c with ⟨n, w, bp, mode, e, p, a, d, misc⟩
    cases mode
    · exact Graph.fixed_history_bridge _ hn rfl x t
    · exact Graph.float_history_bridge _ hn (by intro h; cases h) x t
    · exact Graph.float_history_bridge _ hn (by intro h; cases h) x t
  · exact Graph.misc_history_bridge c m t

/-- Successful resolution discharges the graph bridge's only size premise.
The numerical hypotheses belong to the independent fixed/float contracts below. -/
theorem resolved_graph_execution (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c)
    (x : History (Frame (Component c.mode) c.lanes)) (m : History α) (t : Nat) :
    runGraph c x m t = run c x m t :=
  graph_execution_bridge c (Nat.ne_of_gt (Resolved.positive_dimensions p c hc).2.2.1) x m t

theorem data_independent_of_misc (c : Config)
    (x : History (Frame (Component c.mode) c.lanes)) (m₁ m₂ : History α) (t : Nat) :
    (run c x m₁ t).1 = (run c x m₂ t).1 := rfl

theorem family_fixed_contract (c : Config) (x : History (Frame Int c.lanes))
    (m : History α) (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v)
    (t : Nat) :
    run { c with mode := .fixed } x m t =
      (if c.lanes = 0 then none else
        if c.addLatency+c.convLatency ≤ t then
          (x (t-(c.addLatency+c.convLatency))).map (fixedFormula (halfRange (c.width-1)))
        else none,
       if c.lanes = 0 ∨ c.misc = false then none else
        if c.addLatency+c.convLatency ≤ t then m (t-(c.addLatency+c.convLatency)) else none) := by
  have hd := fixed_history_contract { c with mode := .fixed } x legal t
  have hm := sideband_absence_independent { c with mode := .fixed } m t
  simp only [run, evalMode, latency, ite_true] at *
  rw [hd, hm]
  rfl

theorem family_single_contract (c : Config) (x : History (Frame Float.Value c.lanes))
    (m : History α) (t : Nat) :
    run { c with mode := .single } x m t =
      (if c.lanes = 0 then none else
        if c.addLatency ≤ t then (x (t-c.addLatency)).map (executeFloat (floatFormat c)) else none,
       if c.lanes = 0 ∨ c.misc = false then none else
        if c.addLatency ≤ t then m (t-c.addLatency) else none) := by
  have hd := float_history_contract { c with mode := .single } x t
  have hm := sideband_absence_independent { c with mode := .single } m t
  simp only [run, evalMode, latency] at *
  rw [hd, hm]
  rfl

theorem family_custom_contract (c : Config) (x : History (Frame Float.Value c.lanes))
    (m : History α) (t : Nat) :
    run { c with mode := .custom } x m t =
      (if c.lanes = 0 then none else
        if c.addLatency ≤ t then (x (t-c.addLatency)).map (executeFloat (floatFormat c)) else none,
       if c.lanes = 0 ∨ c.misc = false then none else
        if c.addLatency ≤ t then m (t-c.addLatency) else none) := by
  have hd := float_history_contract { c with mode := .custom } x t
  have hm := sideband_absence_independent { c with mode := .custom } m t
  simp only [run, evalMode, latency] at *
  rw [hd, hm]
  rfl

def evalFloatTagged (c : Config) (x : History (Frame Float.Value c.lanes)) (t : Nat) :
    Option (Event (Outputs Float.Value c.lanes)) :=
  if c.lanes = 0 then none else staged c.addLatency 0
    (mapEvent (floatArithmetic (floatFormat c))) (mapEvent reassemble) (stamp x) t

theorem tagged_float_projection (c : Config) (x : History (Frame Float.Value c.lanes)) (t : Nat) :
    (evalFloatTagged c x t).map Event.payload = evalFloat c x t := by
  simp only [evalFloatTagged, evalFloat, staged_contract, pipeline_formula]
  split
  · rfl
  · split
    · simp [stamp, mapEvent, Option.map_map, Function.comp_def]
    · rfl

theorem tagged_float_contract (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame Float.Value c.lanes)) (t : Nat)
    (e : Event (Outputs Float.Value c.lanes)) (he : evalFloatTagged c x t = some e) :
    t = e.sourceClock+c.addLatency ∧
    ∃ v, x e.sourceClock = some v ∧ FloatingContract (floatFormat c) v e.payload := by
  simp only [evalFloatTagged, ite_eq_right hn, staged_contract, Nat.add_zero, pipeline_formula] at he
  split at he
  · rename_i ht
    unfold stamp at he
    cases hx : x (t-c.addLatency) with
    | none => simp [hx] at he
    | some v =>
      simp only [hx, Option.map_some, Option.some.injEq, mapEvent] at he
      cases he
      dsimp only
      exact ⟨by omega, v, hx, float_sample_contract _ _⟩
  · contradiction

theorem tagged_float_no_duplication (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame Float.Value c.lanes)) (t u : Nat)
    (e f : Event (Outputs Float.Value c.lanes))
    (he : evalFloatTagged c x t = some e) (hf : evalFloatTagged c x u = some f)
    (hs : e.sourceClock = f.sourceClock) : t = u := by
  have h1 := (tagged_float_contract c hn x t e he).1
  have h2 := (tagged_float_contract c hn x u f hf).1
  omega

theorem tagged_float_order (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame Float.Value c.lanes)) (t u : Nat)
    (e f : Event (Outputs Float.Value c.lanes))
    (he : evalFloatTagged c x t = some e) (hf : evalFloatTagged c x u = some f)
    (hs : e.sourceClock < f.sourceClock) : t < u := by
  have h1 := (tagged_float_contract c hn x t e he).1
  have h2 := (tagged_float_contract c hn x u f hf).1
  omega

theorem tagged_fixed_order (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame Int c.lanes))
    (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v)
    (t u : Nat) (e f : Event (Outputs Int c.lanes))
    (he : evalFixedTagged c x t = some e) (hf : evalFixedTagged c x u = some f)
    (hs : e.sourceClock < f.sourceClock) : t < u := by
  have h1 := (tagged_fixed_contract c hn x legal t e he).1
  have h2 := (tagged_fixed_contract c hn x legal u f hf).1
  omega

theorem joint_fixed_delivery (c : Config) (hn : c.lanes ≠ 0) (hm : c.misc = true)
    (x : History (Frame Int c.lanes)) (m : History α)
    (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v)
    (s : Nat) (v : Frame Int c.lanes) (u : α) (hx : x s = some v) (hu : m s = some u) :
    run { c with mode := .fixed } x m (s+c.addLatency+c.convLatency) =
      (some (fixedFormula (halfRange (c.width-1)) v), some u) := by
  rw [family_fixed_contract c x m legal]
  have hs : s+c.addLatency+c.convLatency-(c.addLatency+c.convLatency) = s := by omega
  have ht : c.addLatency+c.convLatency ≤ s+c.addLatency+c.convLatency := by omega
  simp [hn, hm, ht, hs, hx, hu]
  rfl

theorem joint_float_delivery (c : Config) (hn : c.lanes ≠ 0) (hm : c.misc = true)
    (x : History (Frame Float.Value c.lanes)) (m : History α)
    (s : Nat) (v : Frame Float.Value c.lanes) (u : α) (hx : x s = some v) (hu : m s = some u) :
    run { c with mode := .custom } x m (s+c.addLatency) =
      (some (executeFloat (floatFormat c) v), some u) := by
  rw [family_custom_contract c x m]
  simp [hn, hm, hx, hu]
  rfl

theorem joint_single_delivery (c : Config) (hn : c.lanes ≠ 0) (hm : c.misc = true)
    (x : History (Frame Float.Value c.lanes)) (m : History α)
    (s : Nat) (v : Frame Float.Value c.lanes) (u : α) (hx : x s = some v) (hu : m s = some u) :
    run { c with mode := .single } x m (s+c.addLatency) =
      (some (executeFloat (floatFormat c) v), some u) := by
  rw [family_single_contract c x m]
  simp [hn, hm, hx, hu]
  rfl

theorem empty_family_contract (c : Config) (hn : c.lanes = 0)
    (x : History (Frame (Component c.mode) c.lanes)) (m : History α) (t : Nat) :
    run c x m t = (none, none) := by
  rcases c with ⟨n, w, bp, mode, e, p, a, k, misc⟩
  cases mode <;> simp_all [run, evalMode, evalFixed, evalFloat, sideband] <;> rfl

end Casper.Blocks.HilbertFamily

/-! Source-order construction of each packed half-add lane. Node numbering is
local to the lane. The executable numerical interpretation is at subsystem ports. -/
namespace Casper.Blocks.HilbertFamily.Drawing

structure Build where
  lane : Nat
  next : Nat
  net : Net

abbrev Builder := StateM Build

def emit (kind : String) (sources : List String) (ps : Settings) : Builder String := do
  let s ← get
  let label := kind ++ "_" ++ toString s.lane ++ "_" ++ toString s.next
  let edges := sources.zipIdx.map fun p => (p.1,pin label (p.2+1))
  let block := leaf label ("xbsIndex_r4/" ++ kind) ps
  set (Build.mk s.lane (s.next+1) ⟨s.net.parts ++ [block],s.net.edges ++ edges⟩)
  return pin label 1

def field (x : String) (low bits : Nat) (flag : Bool) : Builder String :=
  emit "Slice" [x] [("mode","Lower Bit Location + Width"),("base0","LSB of Input"),
    ("bit0",toString low),("nbits",toString bits),("boolean_output",if flag then "on" else "off")]

def bit (x : String) (i : Nat) : Builder String := field x i 1 true

def cat (xs : List String) : Builder String := emit "Concat" xs [("num_inputs",toString xs.length)]

def constant (value bits : Nat) : Builder String :=
  emit "Constant" [] [("const",toString value),("n_bits",toString bits),
    ("arith_type","Unsigned"),("bin_pt","0"),("explicit_period","off")]

def mux (control zero one : String) : Builder String :=
  emit "Mux" [control,zero,one] [("inputs","2"),("latency","0")]

def cmp (a b mode : String) : Builder String :=
  emit "Relational" [a,b] [("mode",mode),("latency","0")]

def nonzero (x : String) (bits : Nat) : Builder String := do
  cmp x (← constant 0 bits) "a>b"

def gate (op a b : String) : Builder String :=
  emit "Logical" [a,b] [("logical_function",op),("inputs","2"),("latency","0")]

def arith (op a b : String) (bits : Nat) : Builder String :=
  emit "AddSub" [a,b] [("mode",op),("precision","User defined"),("arith_type","Unsigned"),
    ("n_bits",toString bits),("bin_pt","0"),("quantization","Truncate"),("overflow","Wrap"),
    ("latency","0"),("en","off"),("use_behavioral_HDL","on"),("hw_selection","Fabric")]

def pipe (x : String) (clocks : Nat) : Builder String :=
  if clocks > 0 then emit "Delay" [x] [("latency",toString clocks),("reg_retiming","on")]
  else pure x

def jam (x : String) (bits step : Nat) : Builder String := do
  let sticky ← nonzero (← field x 0 (step+1) false) (step+1)
  if step+1 = bits then cat [← constant 0 step, sticky]
  else cat [← constant 0 step, ← field x (step+1) (bits-step-1) false, sticky]

def align (x amount : String) (bits e : Nat) : Builder String := do
  let mut y := x
  for power in List.range (min e ((bits-1).log2+1)) do
    y ← mux (← bit amount power) y (← jam y bits (2^power))
  if 2^e > bits then
    mux (← cmp amount (← constant (bits-1) e) "a>b") y
      (← cat [← constant 0 (bits-1), ← nonzero x bits])
  else return y

def normalize (x exp : String) (m e : Nat) : Builder (String × String) := do
  let mut frac := x
  let mut exponent := exp
  for power in (List.range ((min (m-1) (2^e-2)).log2+1)).reverse do
    let step := 2^power
    let stepExp ← constant step e
    let upper ← field frac (m-step) step false
    let zero ← cmp upper (← constant 0 step) "a=b"
    let shift ← gate "AND" zero (← cmp exponent stepExp "a>b")
    frac ← mux shift frac (← cat [← field frac 0 (m-step) false, ← constant 0 step])
    exponent ← mux shift exponent (← arith "Subtraction" exponent stepExp e)
  return (frac,exponent)

def alignClocks (d : Nat) : Nat := d/3
def sumClocks (d : Nat) : Nat := (d+2)/3
def tailClocks (d : Nat) : Nat := d-alignClocks d-sumClocks d

theorem stage_alignment (d : Nat) :
    alignClocks d = d/3 ∧ sumClocks d = (d+2)/3 ∧
    alignClocks d + sumClocks d + tailClocks d = d := by
  unfold tailClocks alignClocks sumClocks
  omega

structure Aligned where
  large : String
  small : String
  signs : String
  exponent : String
  sign : String
  special : String
  nan : String

def unpack (a b : String) (sub : Bool) (e f : Nat) : Builder Aligned := do
  let w := e+f
  let am ← field a 0 (w-1) false
  let bm ← field b 0 (w-1) false
  let sa ← bit a (w-1)
  let sb ← bit b (w-1)
  let sb ← if sub then emit "Inverter" [sb] [("latency","0")] else pure sb
  let swap ← cmp am bm "a<b"
  let large ← mux swap am bm
  let small ← mux swap bm am
  let sign ← mux swap sa sb
  let opposite ← gate "XOR" sa sb
  let cancel ← gate "AND" opposite (← cmp am bm "a=b")
  let sign ← gate "AND" sign (← emit "Inverter" [cancel] [("latency","0")])
  let le ← field large (f-1) e false
  let se ← field small (f-1) e false
  let lf ← field large 0 (f-1) false
  let sf ← field small 0 (f-1) false
  let special ← cmp le (← constant (2^e-1) e) "a=b"
  let both ← gate "AND" special (← cmp se (← constant (2^e-1) e) "a=b")
  let nan ← gate "OR" (← nonzero lf (f-1)) (← gate "AND" both opposite)
  let nl ← nonzero le e
  let ns ← nonzero se e
  let lm ← cat [nl,lf,← constant 0 3]
  let sm ← cat [ns,sf,← constant 0 3]
  let exp ← mux nl (← constant 1 e) le
  let se ← mux ns (← constant 1 e) se
  let dist ← arith "Subtraction" exp se e
  let sm ← align sm dist (f+3) e
  return ⟨lm,sm,opposite,exp,sign,special,nan⟩

def halfAdd (a b : String) (sub : Bool) (e f d : Nat) : Builder String := do
  let u ← unpack a b sub e f
  let m := f+3
  let l ← pipe u.large (alignClocks d)
  let r ← pipe u.small (alignClocks d)
  let different ← pipe u.signs (alignClocks d)
  let total ← mux different (← arith "Addition" l r (m+1)) (← arith "Subtraction" l r (m+1))
  let total ← pipe total (sumClocks d)
  let delay := alignClocks d + sumClocks d
  let exp ← pipe u.exponent delay
  let sign ← pipe u.sign delay
  let special ← pipe u.special delay
  let nan ← pipe u.nan delay
  let one ← constant 1 e
  let shift ← gate "OR" (← bit total m) (← cmp exp one "a=b")
  let frac ← mux shift (← field total 0 m false) (← field (← jam total (m+1) 1) 0 m false)
  let exp ← mux shift (← arith "Subtraction" exp one e) exp
  let (frac,exp) ← normalize frac exp m e
  let tail ← gate "OR" (← bit frac 3) (← nonzero (← field frac 0 2 false) 2)
  let up ← gate "AND" (← bit frac 2) tail
  let rounded ← arith "Addition" (← field frac 3 f false) (← field up 0 1 false) (f+1)
  let carry ← bit rounded f
  let normal ← gate "OR" carry (← bit rounded (f-1))
  let exp ← mux carry exp (← arith "Addition" exp one e)
  let exp ← mux normal (← constant 0 e) exp
  let frac ← field rounded 0 (f-1) false
  let quiet ← field nan 0 1 false
  let mut q := quiet
  if f-1 > 1 then q ← cat [quiet,← constant 0 (f-2)]
  let exp ← mux special exp (← constant (2^e-1) e)
  let frac ← mux special frac q
  pipe (← cat [sign,exp,frac]) (tailClocks d)

def packedLane (c : Config) (sub : Bool) (i : Nat) : Net :=
  let k := i+1
  let (out,s) := (halfAdd (pin "a_split" k) (pin "b_split" k) sub c.expWidth c.precision
    c.addLatency).run ⟨k,1,⟨[],[]⟩⟩
  ⟨s.net.parts,s.net.edges ++ [(out,pin "pack" k)]⟩

def floatingAdd (c : Config) (name : String) (sub : Bool) : Block :=
  let w := c.expWidth + c.precision
  inside ("fp_" ++ name) "built-in/SubSystem" []
    (combine ⟨[port true "a" 1,port true "b" 2,
      expandBus "a_split" c.lanes w 0 false false,expandBus "b_split" c.lanes w 0 false false,
      createBus "pack" c.lanes,port false "result" 1],
      [("a/1","a_split/1"),("b/1","b_split/1"),("pack/1","result/1")]⟩
      ((List.range c.lanes).map (packedLane c sub)))

def arithmeticChild (c : Config) (custom : Bool) (name : String) (sub : Bool) : Block :=
  if c.mode = .fixed then fixedAdd c custom name sub else floatingAdd c name sub

def hierarchy (c : Config) (custom : Bool) : Net :=
  let n := c.lanes
  let w := c.width
  let op := arithmeticChild c custom
  if n = 0 then ⟨[],[]⟩ else
    ⟨[port true "a" 1,port true "b" 2,munge "munge_a" n w true,munge "munge_b" n w true,
      expandBus "bus_expand_a" 2 (w*n) 0 false false,expandBus "bus_expand_b" 2 (w*n) 0 false false,
      op "add_even_real" false,op "sub_odd_imag" true,op "sub_even_imag" true,op "add_odd_real" false,
      leaf "Concat" "xbsIndex_r4/Concat" [("num_inputs","4")],
      expandBus "bus_expand" 4 (w*n) 0 false false,ri "ri_to_c",ri "ri_to_c1",
      munge "munge_even" n w false,munge "munge_odd" n w false,port false "even" 1,port false "odd" 2] ++
     (if c.mode = .fixed then [post c false,post c true] else []) ++
     (if c.misc then [port true "misci" 3,leaf "dmisc" "xbsIndex_r4/Delay"
       [("reg_retiming","on"),("latency",toString (latency c))],port false "misco" 3] else []),
     wires c⟩

def project (g : Net) : Graph.Drawing := ⟨g.parts.map nameOf,g.edges⟩

theorem hierarchy_projection (c : Config) (custom : Bool) :
    project (hierarchy c custom) = Graph.drawing c := by
  by_cases hn : c.lanes = 0
  · simp [project,hierarchy,Graph.drawing,nodes,wires,hn]
  · by_cases hm : c.mode = .fixed <;> cases hb : c.misc <;>
      simp only [project,hierarchy,hn,ite_false,Graph.drawing,nodes,commonNodes,
        arithmeticChild,arithmeticName,hm,hb,ite_true,Bool.false_eq_true] <;> rfl

theorem misc_alignment (c : Config) (hm : c.mode ≠ .fixed) :
    latency c = alignClocks c.addLatency + sumClocks c.addLatency + tailClocks c.addLatency ∧
    latency c = c.addLatency := by
  simp [latency,hm,(stage_alignment c.addLatency).2.2]

/- Exact source equations for the represented operations and all ordered parameters. -/
theorem emit_equation (kind : String) (sources : List String) (ps : Settings) :
    emit kind sources ps = (
    do
      let s ← get
      let label := kind ++ "_" ++ toString s.lane ++ "_" ++ toString s.next
      let edges := sources.zipIdx.map fun p => (p.1,pin label (p.2+1))
      let block := leaf label ("xbsIndex_r4/" ++ kind) ps
      set (Build.mk s.lane (s.next+1) ⟨s.net.parts ++ [block],s.net.edges ++ edges⟩)
      return pin label 1) := rfl

theorem field_equation (x : String) (low bits : Nat) (flag : Bool) :
    field x low bits flag = (
      emit "Slice" [x] [("mode","Lower Bit Location + Width"),("base0","LSB of Input"),
        ("bit0",toString low),("nbits",toString bits),("boolean_output",if flag then "on" else "off")]) := rfl

theorem bit_equation (x : String) (i : Nat) :
    bit x i = (field x i 1 true) := rfl

theorem cat_equation (xs : List String) :
    cat xs = (emit "Concat" xs [("num_inputs",toString xs.length)]) := rfl

theorem constant_equation (value bits : Nat) :
    constant value bits = (
      emit "Constant" [] [("const",toString value),("n_bits",toString bits),
        ("arith_type","Unsigned"),("bin_pt","0"),("explicit_period","off")]) := rfl

theorem mux_equation (control zero one : String) :
    mux control zero one = (emit "Mux" [control,zero,one] [("inputs","2"),("latency","0")]) := rfl

theorem cmp_equation (a b mode : String) :
    cmp a b mode = (emit "Relational" [a,b] [("mode",mode),("latency","0")]) := rfl

theorem nonzero_equation (x : String) (bits : Nat) :
    nonzero x bits = (
    do
      cmp x (← constant 0 bits) "a>b") := rfl

theorem gate_equation (op a b : String) :
    gate op a b = (emit "Logical" [a,b] [("logical_function",op),("inputs","2"),("latency","0")]) := rfl

theorem arith_equation (op a b : String) (bits : Nat) :
    arith op a b bits = (
      emit "AddSub" [a,b] [("mode",op),("precision","User defined"),("arith_type","Unsigned"),
        ("n_bits",toString bits),("bin_pt","0"),("quantization","Truncate"),("overflow","Wrap"),
        ("latency","0"),("en","off"),("use_behavioral_HDL","on"),("hw_selection","Fabric")]) := rfl

theorem pipe_equation (x : String) (clocks : Nat) :
    pipe x clocks = (
      if clocks > 0 then emit "Delay" [x] [("latency",toString clocks),("reg_retiming","on")]
      else pure x) := rfl

theorem jam_equation (x : String) (bits step : Nat) :
    jam x bits step = (
    do
      let sticky ← nonzero (← field x 0 (step+1) false) (step+1)
      if step+1 = bits then cat [← constant 0 step, sticky]
      else cat [← constant 0 step, ← field x (step+1) (bits-step-1) false, sticky]) := rfl

theorem align_equation (x amount : String) (bits e : Nat) :
    align x amount bits e = (
    do
      let mut y := x
      for power in List.range (min e ((bits-1).log2+1)) do
        y ← mux (← bit amount power) y (← jam y bits (2^power))
      if 2^e > bits then
        mux (← cmp amount (← constant (bits-1) e) "a>b") y
          (← cat [← constant 0 (bits-1), ← nonzero x bits])
      else return y) := rfl

theorem normalize_equation (x exp : String) (m e : Nat) :
    normalize x exp m e = (
    do
      let mut frac := x
      let mut exponent := exp
      for power in (List.range ((min (m-1) (2^e-2)).log2+1)).reverse do
        let step := 2^power
        let stepExp ← constant step e
        let upper ← field frac (m-step) step false
        let zero ← cmp upper (← constant 0 step) "a=b"
        let shift ← gate "AND" zero (← cmp exponent stepExp "a>b")
        frac ← mux shift frac (← cat [← field frac 0 (m-step) false, ← constant 0 step])
        exponent ← mux shift exponent (← arith "Subtraction" exponent stepExp e)
      return (frac,exponent)) := rfl

theorem alignClocks_equation (d : Nat) :
    alignClocks d = (d/3) := rfl

theorem sumClocks_equation (d : Nat) :
    sumClocks d = ((d+2)/3) := rfl

theorem tailClocks_equation (d : Nat) :
    tailClocks d = (d-alignClocks d-sumClocks d) := rfl

theorem unpack_equation (a b : String) (sub : Bool) (e f : Nat) :
    unpack a b sub e f = (
    do
      let w := e+f
      let am ← field a 0 (w-1) false
      let bm ← field b 0 (w-1) false
      let sa ← bit a (w-1)
      let sb ← bit b (w-1)
      let sb ← if sub then emit "Inverter" [sb] [("latency","0")] else pure sb
      let swap ← cmp am bm "a<b"
      let large ← mux swap am bm
      let small ← mux swap bm am
      let sign ← mux swap sa sb
      let opposite ← gate "XOR" sa sb
      let cancel ← gate "AND" opposite (← cmp am bm "a=b")
      let sign ← gate "AND" sign (← emit "Inverter" [cancel] [("latency","0")])
      let le ← field large (f-1) e false
      let se ← field small (f-1) e false
      let lf ← field large 0 (f-1) false
      let sf ← field small 0 (f-1) false
      let special ← cmp le (← constant (2^e-1) e) "a=b"
      let both ← gate "AND" special (← cmp se (← constant (2^e-1) e) "a=b")
      let nan ← gate "OR" (← nonzero lf (f-1)) (← gate "AND" both opposite)
      let nl ← nonzero le e
      let ns ← nonzero se e
      let lm ← cat [nl,lf,← constant 0 3]
      let sm ← cat [ns,sf,← constant 0 3]
      let exp ← mux nl (← constant 1 e) le
      let se ← mux ns (← constant 1 e) se
      let dist ← arith "Subtraction" exp se e
      let sm ← align sm dist (f+3) e
      return ⟨lm,sm,opposite,exp,sign,special,nan⟩) := rfl

theorem halfAdd_equation (a b : String) (sub : Bool) (e f d : Nat) :
    halfAdd a b sub e f d = (
    do
      let u ← unpack a b sub e f
      let m := f+3
      let l ← pipe u.large (alignClocks d)
      let r ← pipe u.small (alignClocks d)
      let different ← pipe u.signs (alignClocks d)
      let total ← mux different (← arith "Addition" l r (m+1)) (← arith "Subtraction" l r (m+1))
      let total ← pipe total (sumClocks d)
      let delay := alignClocks d + sumClocks d
      let exp ← pipe u.exponent delay
      let sign ← pipe u.sign delay
      let special ← pipe u.special delay
      let nan ← pipe u.nan delay
      let one ← constant 1 e
      let shift ← gate "OR" (← bit total m) (← cmp exp one "a=b")
      let frac ← mux shift (← field total 0 m false) (← field (← jam total (m+1) 1) 0 m false)
      let exp ← mux shift (← arith "Subtraction" exp one e) exp
      let (frac,exp) ← normalize frac exp m e
      let tail ← gate "OR" (← bit frac 3) (← nonzero (← field frac 0 2 false) 2)
      let up ← gate "AND" (← bit frac 2) tail
      let rounded ← arith "Addition" (← field frac 3 f false) (← field up 0 1 false) (f+1)
      let carry ← bit rounded f
      let normal ← gate "OR" carry (← bit rounded (f-1))
      let exp ← mux carry exp (← arith "Addition" exp one e)
      let exp ← mux normal (← constant 0 e) exp
      let frac ← field rounded 0 (f-1) false
      let quiet ← field nan 0 1 false
      let mut q := quiet
      if f-1 > 1 then q ← cat [quiet,← constant 0 (f-2)]
      let exp ← mux special exp (← constant (2^e-1) e)
      let frac ← mux special frac q
      pipe (← cat [sign,exp,frac]) (tailClocks d)) := rfl

theorem packedLane_equation (c : Config) (sub : Bool) (i : Nat) :
    packedLane c sub i = (
      let k := i+1
      let (out,s) := (halfAdd (pin "a_split" k) (pin "b_split" k) sub c.expWidth c.precision
        c.addLatency).run ⟨k,1,⟨[],[]⟩⟩
      ⟨s.net.parts,s.net.edges ++ [(out,pin "pack" k)]⟩) := rfl

theorem floatingAdd_equation (c : Config) (name : String) (sub : Bool) :
    floatingAdd c name sub = (
      let w := c.expWidth + c.precision
      inside ("fp_" ++ name) "built-in/SubSystem" []
        (combine ⟨[port true "a" 1,port true "b" 2,
          expandBus "a_split" c.lanes w 0 false false,expandBus "b_split" c.lanes w 0 false false,
          createBus "pack" c.lanes,port false "result" 1],
          [("a/1","a_split/1"),("b/1","b_split/1"),("pack/1","result/1")]⟩
          ((List.range c.lanes).map (packedLane c sub)))) := rfl

theorem arithmeticChild_equation (c : Config) (custom : Bool) (name : String) (sub : Bool) :
    arithmeticChild c custom name sub = (if c.mode = .fixed then fixedAdd c custom name sub else floatingAdd c name sub) := rfl

theorem hierarchy_equation (c : Config) (custom : Bool) :
    hierarchy c custom = (
      let n := c.lanes
      let w := c.width
      let op := arithmeticChild c custom
      if n = 0 then ⟨[],[]⟩ else
        ⟨[port true "a" 1,port true "b" 2,munge "munge_a" n w true,munge "munge_b" n w true,
          expandBus "bus_expand_a" 2 (w*n) 0 false false,expandBus "bus_expand_b" 2 (w*n) 0 false false,
          op "add_even_real" false,op "sub_odd_imag" true,op "sub_even_imag" true,op "add_odd_real" false,
          leaf "Concat" "xbsIndex_r4/Concat" [("num_inputs","4")],
          expandBus "bus_expand" 4 (w*n) 0 false false,ri "ri_to_c",ri "ri_to_c1",
          munge "munge_even" n w false,munge "munge_odd" n w false,port false "even" 1,port false "odd" 2] ++
         (if c.mode = .fixed then [post c false,post c true] else []) ++
         (if c.misc then [port true "misci" 3,leaf "dmisc" "xbsIndex_r4/Delay"
           [("reg_retiming","on"),("latency",toString (latency c))],port false "misco" 3] else []),
         wires c⟩) := rfl

theorem project_equation (g : Net) :
    project g = (⟨g.parts.map nameOf,g.edges⟩) := rfl

end Casper.Blocks.HilbertFamily.Drawing

namespace Casper.Blocks.HilbertFamily.Drawing
open Mask

/-- Changes in a disabled field still participate in the ordered child key.
The child callback receives evaluated pairs in mask-initialization order. -/
inductive Child where
  | addsub | convert | scale | create | expand | munge
  deriving DecidableEq

def nums (xs : List Int) : Value :=
  .numeric .double [1,xs.length] (xs.map fun (x : Int) => ⟨.finite x,none⟩)

def childDefaults : Child → List Value
  | .addsub =>
    [.text "drawing_revision",num 4,.text "opmode",num 0,
     .text "n_bits_a",num 8,.text "bin_pt_a",num 3,.text "type_a",num 1,
     .text "n_bits_b",num 4,.text "bin_pt_b",num 3,.text "type_b",num 1,
     .text "n_bits_out",num 8,.text "bin_pt_out",num 3,.text "type_out",num 1,
     .text "pipeline_en",.text "off",.text "pipeline_latency",num 0,
     .text "floating_point",.text "off",.text "float_type",.text "single",
     .text "exp_width",num 6,.text "frac_width",num 19,.text "overflow",num 1,
     .text "quantization",num 0,.text "add_implementation",.text "fabric core",
     .text "csp_latency",num 1,.text "async",.text "off",.text "cmplx",.text "on",
     .text "misc",.text "on"]
  | .convert =>
    [.text "drawing_revision",num 5,.text "drawing_version",num 2,
     .text "n_bits_in",nums [8,8,8],.text "bin_pt_in",num 8,.text "type_in",num 1,
     .text "cmplx",.text "off",.text "n_bits_out",num 8,.text "bin_pt_out",num 4,
     .text "type_out",num 1,.text "overflow",num 1,.text "quantization",num 1,
     .text "misc",.text "on",.text "csp_latency",num 2,.text "of",.text "on",
     .text "reg_retiming",.text "on"]
  | .scale =>
    [.text "drawing_revision",num 3,.text "n_bits_in",nums [9,9,9,9],.text "bin_pt_in",num 8,
     .text "type_in",num 1,.text "cmplx",.text "off",.text "scale_factor",num (-1),
     .text "misc",.text "on"]
  | .create => [.text "inputNum",num 2]
  | .expand =>
    [.text "mode",.text "divisions of equal size",.text "outputNum",num 2,
     .text "outputWidth",num 8,.text "outputBinaryPt",num 7,.text "outputArithmeticType",num 1,
     .text "outputToWorkspace",.text "off",.text "variablePrefix",.text "out",
     .text "outputToModelAsWell",.text "off",.text "block_version",num 1,.text "draw_version",num 3]
  | .munge =>
    [.text "divisions",num 4,.text "div_size",nums [32,0,16,16],.text "order",nums [3,0,1,2],
     .text "arith_type_out",.text "Unsigned",.text "bin_pt_out",num 0,.text "draw_version",num 3]

def childNames : Child → List String
  | .addsub => ["opmode","n_bits_a","bin_pt_a","type_a","n_bits_b","bin_pt_b","type_b",
      "n_bits_out","bin_pt_out","floating_point","float_type","exp_width","frac_width","type_out",
      "overflow","quantization","add_implementation","csp_latency","pipeline_en","pipeline_latency",
      "cmplx","misc","async"]
  | .scale => ["n_bits_in","bin_pt_in","type_in","cmplx","scale_factor","misc"]
  | .convert => ["n_bits_in","bin_pt_in","cmplx","n_bits_out","bin_pt_out","quantization",
      "overflow","csp_latency","misc","of"]
  | .create => ["inputNum"]
  | .expand => ["mode","outputNum","outputWidth","outputBinaryPt","outputArithmeticType",
      "show_format","outputToWorkspace","variablePrefix","outputToModelAsWell"]
  | .munge => ["divisions","div_size","order","arith_type_out","bin_pt_out"]

def childKey (kind : Child) (read : String → Value) : List Value :=
  [.text "defaults",vector (childDefaults kind)] ++
    (childNames kind).flatMap (fun k => [.text k, read k])

def childCache (kind : Child) (old : Saved) (hashcell : List Value → Nat) (xs : List Value) : Bool :=
  if kind = .expand ∨ kind = .munge then exactHit old hashcell xs else hit old hashcell xs

def beginRedraw (kind : Child) (old : Saved) : Saved :=
  if kind = .addsub ∨ kind = .convert ∨ kind = .scale then { old with hash := none } else old

inductive Action where
  | reject | retain (previous : Net) | redraw (before after : Saved) (fresh : Net)

/-- For an existing matching child, a hit keeps its actual contents. Replacement
and new placement use their own imported library state. -/
def childAction (kind : Child) (ctx : Context) (evaluated : List String)
    (read : String → Value) (valid : Bool) (previous fresh : Net) : Action :=
  let xs := childKey kind read
  if kind ≠ .munge ∧ !valid then .reject
  else if !validateEmpty evaluated ctx.probe xs then .reject
  else if childCache kind ctx.old ctx.hashcell xs then .retain previous
  else if !valid then .reject
  else .redraw (beginRedraw kind ctx.old) (save ctx.library ctx.hashcell xs) fresh

def laneIntegers (allowLogical : Bool) (x : Value) : Option (List Int) :=
  match x with
  | .numeric kind [r,c] ns =>
    if (allowLogical || kind != .logical) && (r == 1 || c == 1) && r*c == ns.length && !ns.isEmpty then
      ns.mapM (fun v => integral (.numeric kind [1,1] [v]))
    else none
  | _ => none

def uniform (read : String → Value) (name : String) (check : Int → Bool) : Bool :=
  match laneIntegers true (read name) with
  | some xs => xs.all check
  | none => false

/-- Input checks specialized to the supplied positive, nonempty Hilbert lane descriptors. -/
def generatedValid (kind : Child) (read : String → Value) : Bool :=
  let natural := fun k => (integral (read k)).getD (-1) ≥ 0
  let widths := fun k => uniform read k (fun v => v > 0)
  let points := fun k => uniform read k (fun _ => true)
  let signed := fun k => uniform read k (fun v => v == 1)
  let numeric := fun k => (laneIntegers false (read k)).isSome
  match kind with
  | .create => numeric "inputNum" && natural "inputNum"
  | .expand =>
    let equal := strcmp (read "mode") "divisions of equal size"
    let n := (integral (read "outputNum")).getD 0
    let bits := ((laneIntegers false (read "outputWidth")).getD []).sum
    (!equal || (numeric "outputNum" && n > 0)) && numeric "outputWidth" && widths "outputWidth" &&
      (if equal then n*bits else bits) ≤ 2^53 && numeric "outputBinaryPt" &&
      numeric "outputArithmeticType" && uniform read "outputArithmeticType" (fun t => t == 0 || t == 1)
  | .munge =>
    let n := (integral (read "divisions")).getD 0
    let sizes := (laneIntegers true (read "div_size")).getD []
    let order := (laneIntegers true (read "order")).getD []
    0 < n && n ≤ 1024 && sizes.length == n.toNat && widths "div_size" && sizes.sum ≤ 2^53 &&
      order.length == n.toNat && order.all (fun i => 0 ≤ i && i < n)
  | .addsub =>
    natural "csp_latency" && widths "n_bits_a" && widths "n_bits_b" && widths "n_bits_out" &&
    points "bin_pt_a" && points "bin_pt_b" && points "bin_pt_out" &&
    signed "type_a" && signed "type_b" && signed "type_out" &&
    uniform read "opmode" (fun x => x == 0 || x == 1) &&
    uniform read "quantization" (· == 0) && uniform read "overflow" (· == 0)
  | .scale => widths "n_bits_in" && points "bin_pt_in" && signed "type_in" &&
      uniform read "scale_factor" (· == -1)
  | .convert => widths "n_bits_in" && points "bin_pt_in" && widths "n_bits_out" &&
      points "bin_pt_out" && uniform read "quantization" (· == 2) && uniform read "overflow" (· == 1)

def childStep (kind : Child) (ctx : Context) (es : List String) (read : String → Value)
    (previous fresh : Net) : Action :=
  childAction kind ctx es read (generatedValid kind read) previous fresh

theorem child_validation_first (kind : Child) (ctx : Context) (es : List String)
    (read : String → Value) (prior fresh : Net) (hk : kind ≠ .munge) :
    childAction kind ctx es read false prior fresh = .reject := by simp [childAction,hk]

theorem typed_child_rejection (kind : Child) (ctx : Context) (es : List String)
    (read : String → Value) (prior fresh : Net) (hk : kind ≠ .munge)
    (bad : generatedValid kind read = false) :
    childStep kind ctx es read prior fresh = .reject := by
  rw [childStep,bad,child_validation_first kind ctx es read prior fresh hk]

theorem child_reuse (kind : Child) (ctx : Context) (es : List String)
    (read : String → Value) (prior fresh : Net)
    (hv : validateEmpty es ctx.probe (childKey kind read) = true)
    (hh : childCache kind ctx.old ctx.hashcell (childKey kind read) = true) :
    childAction kind ctx es read true prior fresh = .retain prior := by simp [childAction,hv,hh]

theorem child_miss (kind : Child) (ctx : Context) (es : List String)
    (read : String → Value) (prior fresh : Net)
    (hv : validateEmpty es ctx.probe (childKey kind read) = true)
    (hh : childCache kind ctx.old ctx.hashcell (childKey kind read) = false) :
    childAction kind ctx es read true prior fresh =
      .redraw (beginRedraw kind ctx.old) (save ctx.library ctx.hashcell (childKey kind read)) fresh := by
  simp [childAction,hv,hh]

theorem invalidate_arithmetic (old : Saved) :
    (beginRedraw .addsub old).hash = none ∧ (beginRedraw .scale old).hash = none ∧
    (beginRedraw .convert old).hash = none ∧ beginRedraw .expand old = old ∧
    beginRedraw .create old = old ∧ beginRedraw .munge old = old := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

structure ChildCall where
  kind : Child
  ctx : Context
  evaluated : List String
  read : String → Value
  previous : Net
  fresh : Net

structure ChildStepLog where
  kind : Child
  action : Action

inductive SequenceResult where
  | failed (kind : Child) (completed : List ChildStepLog)
  | completed (steps : List ChildStepLog) (parentSaved : Saved)

def runChildren (done : List ChildStepLog) : List ChildCall → Saved → SequenceResult
  | [], parentSaved => .completed done parentSaved
  | call :: rest, parentSaved =>
    match childStep call.kind call.ctx call.evaluated call.read call.previous call.fresh with
    | .reject => .failed call.kind done
    | act => runChildren (done ++ [⟨call.kind, act⟩]) rest parentSaved

theorem runChildren_short_circuit (done : List ChildStepLog) (call : ChildCall)
    (rest : List ChildCall) (parentSaved : Saved)
    (hrej : childStep call.kind call.ctx call.evaluated call.read call.previous call.fresh = .reject) :
    runChildren done (call :: rest) parentSaved = .failed call.kind done := by
  simp [runChildren, hrej]

theorem runChildren_all_ok (done : List ChildStepLog) (parentSaved : Saved) :
    runChildren done [] parentSaved = .completed done parentSaved := rfl

theorem short_circuit_witness (rest : List ChildCall) (parentSaved : Saved) :
    let badAddsub : ChildCall :=
      ⟨.addsub, cold, [], fun _ => num (-1), ⟨[], []⟩, ⟨[], []⟩⟩
    runChildren [] (badAddsub :: rest) parentSaved = .failed .addsub [] := by
  apply runChildren_short_circuit
  exact typed_child_rejection .addsub cold [] (fun _ => num (-1)) ⟨[], []⟩ ⟨[], []⟩
    (by decide) (by decide)

theorem runChildren_equation (done : List ChildStepLog) (call : ChildCall)
    (rest : List ChildCall) (parentSaved : Saved) :
    runChildren done (call :: rest) parentSaved = (
      match childStep call.kind call.ctx call.evaluated call.read call.previous call.fresh with
      | .reject => .failed call.kind done
      | act => runChildren (done ++ [⟨call.kind, act⟩]) rest parentSaved) := rfl

def initializeDrawing (ctx : Context) (xs : List Value) (prior : Net) : Option Net :=
  match initializeMask ctx xs with
  | .unchanged => some prior
  | .emptyDrawing _ => some ⟨[],[]⟩
  | .live c _ => some (hierarchy c (custom (getVar "float_type" (arguments xs))))
  | _ => none

theorem live_projection (ctx : Context) (xs : List Value) (prior : Net) (c : Config) (s : Saved)
    (h : initializeMask ctx xs = .live c s) :
    (initializeDrawing ctx xs prior).map project = some (Graph.drawing c) := by
  simp [initializeDrawing,h,hierarchy_projection]

theorem direct_fixed_drawing (prior : Net) :
    initializeDrawing cold [] prior = some (hierarchy ⟨1,18,17,.fixed,8,24,1,1,false⟩ false) := by
  unfold initializeDrawing
  rw [direct_off_default]
  rfl

theorem childKey_equation (k : Child) (read : String → Value) :
    childKey k read = [.text "defaults",vector (childDefaults k)] ++
      (childNames k).flatMap (fun n => [.text n,read n]) := rfl

theorem childCache_equation (k : Child) (old : Saved) (f : List Value → Nat) (xs : List Value) :
    childCache k old f xs =
      if k = .expand ∨ k = .munge then exactHit old f xs else hit old f xs := rfl

theorem childDefaults_addsub :
    childDefaults .addsub =
    [.text "drawing_revision",num 4,.text "opmode",num 0,
     .text "n_bits_a",num 8,.text "bin_pt_a",num 3,.text "type_a",num 1,
     .text "n_bits_b",num 4,.text "bin_pt_b",num 3,.text "type_b",num 1,
     .text "n_bits_out",num 8,.text "bin_pt_out",num 3,.text "type_out",num 1,
     .text "pipeline_en",.text "off",.text "pipeline_latency",num 0,
     .text "floating_point",.text "off",.text "float_type",.text "single",
     .text "exp_width",num 6,.text "frac_width",num 19,.text "overflow",num 1,
     .text "quantization",num 0,.text "add_implementation",.text "fabric core",
     .text "csp_latency",num 1,.text "async",.text "off",.text "cmplx",.text "on",
     .text "misc",.text "on"] := rfl

theorem childDefaults_convert :
    childDefaults .convert =
    [.text "drawing_revision",num 5,.text "drawing_version",num 2,
     .text "n_bits_in",nums [8,8,8],.text "bin_pt_in",num 8,.text "type_in",num 1,
     .text "cmplx",.text "off",.text "n_bits_out",num 8,.text "bin_pt_out",num 4,
     .text "type_out",num 1,.text "overflow",num 1,.text "quantization",num 1,
     .text "misc",.text "on",.text "csp_latency",num 2,.text "of",.text "on",
     .text "reg_retiming",.text "on"] := rfl

theorem childDefaults_scale :
    childDefaults .scale =
    [.text "drawing_revision",num 3,.text "n_bits_in",nums [9,9,9,9],.text "bin_pt_in",num 8,
     .text "type_in",num 1,.text "cmplx",.text "off",.text "scale_factor",num (-1),
     .text "misc",.text "on"] := rfl

theorem childDefaults_create :
    childDefaults .create = [.text "inputNum",num 2] := rfl

theorem childDefaults_expand :
    childDefaults .expand =
    [.text "mode",.text "divisions of equal size",.text "outputNum",num 2,
     .text "outputWidth",num 8,.text "outputBinaryPt",num 7,.text "outputArithmeticType",num 1,
     .text "outputToWorkspace",.text "off",.text "variablePrefix",.text "out",
     .text "outputToModelAsWell",.text "off",.text "block_version",num 1,.text "draw_version",num 3] := rfl

theorem childDefaults_munge :
    childDefaults .munge =
    [.text "divisions",num 4,.text "div_size",nums [32,0,16,16],.text "order",nums [3,0,1,2],
     .text "arith_type_out",.text "Unsigned",.text "bin_pt_out",num 0,.text "draw_version",num 3] := rfl

theorem childNames_addsub :
    childNames .addsub = ["opmode","n_bits_a","bin_pt_a","type_a","n_bits_b","bin_pt_b","type_b",
      "n_bits_out","bin_pt_out","floating_point","float_type","exp_width","frac_width","type_out",
      "overflow","quantization","add_implementation","csp_latency","pipeline_en","pipeline_latency",
      "cmplx","misc","async"] := rfl

theorem childNames_scale :
    childNames .scale = ["n_bits_in","bin_pt_in","type_in","cmplx","scale_factor","misc"] := rfl

theorem childNames_convert :
    childNames .convert = ["n_bits_in","bin_pt_in","cmplx","n_bits_out","bin_pt_out","quantization",
      "overflow","csp_latency","misc","of"] := rfl

theorem childNames_create :
    childNames .create = ["inputNum"] := rfl

theorem childNames_expand :
    childNames .expand = ["mode","outputNum","outputWidth","outputBinaryPt","outputArithmeticType",
      "show_format","outputToWorkspace","variablePrefix","outputToModelAsWell"] := rfl

theorem childNames_munge :
    childNames .munge = ["divisions","div_size","order","arith_type_out","bin_pt_out"] := rfl

end Casper.Blocks.HilbertFamily.Drawing

namespace Casper.Blocks.HilbertFamily
namespace Simulink
open Casper.Simulink

/-- Floating payload encoding is external to the numerical Hilbert model. -/
def Codec (w : Nat) : Mode → Type
  | .fixed => Unit
  | _ => (BitVec w → Float.Value) × (Float.Value → BitVec w)

def read {w : Nat} : (m : Mode) → Codec w m → BitVec w → Component m
  | .fixed, _ => BitVec.toInt
  | .single, f => f.1
  | .custom, f => f.1

def write {w : Nat} : (m : Mode) → Codec w m → Component m → BitVec w
  | .fixed, _ => BitVec.ofInt w
  | .single, f => f.2
  | .custom, f => f.2

variable (c : Config) (mw : Nat) (codec : Codec c.width c.mode)

def inputs : Ports :=
  noSync (join (bus (Bool × Fin c.lanes × Bool)
    (if c.mode = .fixed then signedTy c.width c.binaryPoint else packed c.width))
    (bus (PLift (c.misc = true)) (packed mw)))

def outputs := inputs

def encode (x : Casper.Simulink.Stream (inputs c mw)) (t : Nat) :
    Option (Frame (Component c.mode) c.lanes) :=
  let field := fun b k q => read c.mode codec
    (((x t).data (.inl (b, k, q))).setWidth c.width)
  let bank := fun b k => Complex.mk (field b k false) (field b k true)
  some ⟨bank false, bank true⟩

def misc (x : Casper.Simulink.Stream (inputs c mw)) (t : Nat) : Option Nat :=
  if h : c.misc then some ((x t).data (.inr ⟨h⟩)).toNat else none

def decode (y : Option (Outputs (Component c.mode) c.lanes) × Option Nat) :
    PortFrame (outputs c mw) :=
  let bits := fun (i : Bool × Fin c.lanes × Bool) (z : Outputs (Component c.mode) c.lanes) =>
    let v := (if i.1 then z.odd else z.even) i.2.1
    (write c.mode codec (if i.2.2 then v.im else v.re)).toNat
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun j => (y.1.map (bits j)).getD 0)
    (fun _ => y.2.getD 0) i), false⟩

def block : SimulinkBlock (inputs c mw) (outputs c mw) :=
  ⟨fun x => decode c mw codec ∘ run c (encode c mw codec x) (misc c mw x)⟩

def formula : (m : Mode) → Frame (Component m) c.lanes → Outputs (Component m) c.lanes
  | .fixed => fixedFormula (halfRange (c.width - 1))
  | .single => executeFloat (floatFormat c)
  | .custom => executeFloat (floatFormat c)

theorem spec : Spec (block c mw codec) (fun x t =>
    let k := t - latency c
    decode c mw codec
      (if c.lanes = 0 then none else if latency c ≤ t then
        (encode c mw codec x k).map (formula c c.mode) else none,
       if c.lanes = 0 ∨ c.misc = false then none else
        if latency c ≤ t then misc c mw x k else none)) := by
  intro x
  funext t
  unfold block
  simp only [Function.comp_apply]
  apply congrArg (decode c mw codec)
  rcases c with ⟨n, w, bp, m, e, p, a, d, flag⟩
  cases m
  · refine family_fixed_contract ⟨n, w, bp, .fixed, e, p, a, d, flag⟩ _ _ ?_ t
    intro s v hv
    unfold encode at hv
    have he := Option.some.inj hv
    subst v
    intro i
    exact ⟨⟨BitVec.le_toInt _, BitVec.toInt_lt⟩, ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩,
      ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩, ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩⟩
  · exact family_single_contract ⟨n, w, bp, .single, e, p, a, d, flag⟩ _ _ t
  · exact family_custom_contract ⟨n, w, bp, .custom, e, p, a, d, flag⟩ _ _ t

end Simulink
end Casper.Blocks.HilbertFamily
