/- Signed conversion and detector generation at 6989d899ee09873333fdad1b6c182869bcfa027f. -/
import CasperLean.Blocks.ConvertOfProofs

namespace Casper.ConvertOfFamily

open Casper.HW Casper.Convert

/-- Exactly the three quantization choices exposed by the pinned library mask. -/
inductive Quantization
  | truncate | nearestAway | nearestEven
  deriving DecidableEq, Repr

def Quantization.sourceToken : Quantization → String
  | .truncate => "Truncate"
  | .nearestAway => "Round  (unbiased: +/- Inf)"
  | .nearestEven => "Round  (unbiased: even values)"

def Quantization.toFixed : Quantization → Casper.Fixed.Quant
  | .truncate => .truncate
  | .nearestAway => .roundInf
  | .nearestEven => .roundEven

/-- Error remains a separate source option. Its represented hardware projection
is wrap; the drawing retains the normalized vendor token. -/
inductive Overflow
  | wrap | saturate | flagError
  deriving DecidableEq, Repr

def Overflow.sourceToken : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .flagError => "Error"

def Overflow.hardware : Overflow → Casper.Fixed.Ovf
  | .wrap | .flagError => .wrap
  | .saturate => .saturate

/-- Resolved integer parameters. In particular negative widths and latency are
not silently removed by a natural-number public parameter type. Defaults agree
with both the mask and initializer; the mask aliases latency as csp_latency. -/
structure Config where
  wi : Int := 0
  bi : Int := 2
  wo : Int := 8
  bo : Int := 7
  latency : Int := 2
  quantization : Quantization := .truncate
  overflow : Overflow := .wrap
  deriving DecidableEq, Repr

def Config.toLegacy (c : Config) : ConvertOfP where
  bitWidthI := c.wi
  binaryPointI := c.bi
  bitWidthO := c.wo
  binaryPointO := c.bo
  q := c.quantization.toFixed
  o := c.overflow.hardware
  latency := c.latency.toNat


def normalQ (s : String) : String :=
  if s.toLower = "round  (unbiased: even values)" then "Round  (unbiased: Even Values)"
  else if s.toLower = "truncate" then "Truncate"
  else s

def normalO (s : String) : String :=
  if s.toLower = "error" ∨ s.toLower = "flag as error" then "Flag as error"
  else if s.toLower = "wrap" then "Wrap"
  else if s.toLower = "saturate" then "Saturate"
  else s

def Quantization.vendor : Quantization → String
  | .truncate => "Truncate"
  | .nearestAway => "Round  (unbiased: +/- Inf)"
  | .nearestEven => "Round  (unbiased: Even Values)"

def Overflow.vendor : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .flagError => "Flag as error"

def sourceModes : List (Quantization × Overflow) :=
  [(.truncate, .wrap), (.truncate, .saturate), (.truncate, .flagError),
   (.nearestAway, .wrap), (.nearestAway, .saturate), (.nearestAway, .flagError),
   (.nearestEven, .wrap), (.nearestEven, .saturate), (.nearestEven, .flagError)]

theorem modes_complete (q : Quantization) (o : Overflow) :
    (q,o) ∈ sourceModes ∧ normalQ q.sourceToken = q.vendor ∧ normalO o.sourceToken = o.vendor ∧
    normalQ q.vendor = q.vendor ∧ normalO o.vendor = o.vendor := by
  cases q <;> cases o <;> decide +kernel

theorem modes_unique : sourceModes.Nodup := by decide
theorem modes_count : sourceModes.length = 9 := rfl

theorem normalization (s : String) :
    normalQ s = (if s.toLower = "round  (unbiased: even values)" then "Round  (unbiased: Even Values)"
      else if s.toLower = "truncate" then "Truncate" else s) ∧
    normalO s = (if s.toLower = "error" ∨ s.toLower = "flag as error" then "Flag as error"
      else if s.toLower = "wrap" then "Wrap" else if s.toLower = "saturate" then "Saturate" else s) :=
  ⟨rfl,rfl⟩

def Empty (c : Config) : Prop := c.wi = 0 ∨ c.wo = 0
instance (c : Config) : Decidable (Empty c) := by unfold Empty; infer_instance

def Productive (c : Config) : Prop :=
  0 < c.wi ∧ 0 < c.wo ∧ 0 ≤ c.latency ∧ c.wi ≤ 4096 ∧ c.wo ≤ 4096 ∧
    0 ≤ c.bi ∧ c.bi ≤ c.wi ∧ 0 ≤ c.bo ∧ c.bo ≤ c.wo

instance (c : Config) : Decidable (Productive c) := by unfold Productive; infer_instance

def ResolvedDomain (c : Config) : Prop := (0 ≤ c.wi ∧ 0 ≤ c.wo ∧ Empty c) ∨ Productive c

theorem productive_not_empty (c : Config) (hp : Productive c) : ¬ Empty c := by
  unfold Productive at hp
  unfold Empty
  omega

theorem productive_latency (c : Config) (hp : Productive c) :
    (c.latency.toNat : Int) = c.latency := Int.toNat_of_nonneg hp.2.2.1

inductive ConfigClass
  | negativeInput | negativeOutput | empty | formatWidth | inputPoint | outputPoint
  | negativeLatency | productive
  deriving DecidableEq, Repr

/-- The final latency check is the clocked model's domain, after source validation. -/
def classify (c : Config) : ConfigClass :=
  if c.wi < 0 then .negativeInput
  else if c.wo < 0 then .negativeOutput
  else if Empty c then .empty
  else if c.wi > 4096 ∨ c.wo > 4096 then .formatWidth
  else if c.bi < 0 ∨ c.wi < c.bi then .inputPoint
  else if c.bo < 0 ∨ c.wo < c.bo then .outputPoint
  else if c.latency < 0 then .negativeLatency
  else .productive

theorem classify_empty_iff (c : Config) :
    classify c = .empty ↔ 0 ≤ c.wi ∧ 0 ≤ c.wo ∧ Empty c := by
  unfold classify
  split_ifs <;> simp_all

theorem classify_productive_iff (c : Config) : classify c = .productive ↔ Productive c := by
  unfold classify Productive Empty
  split_ifs <;> simp only [false_iff, true_iff] <;> omega

theorem configuration_partition (c : Config) :
    (classify c = .negativeInput ∧ c.wi < 0) ∨
    (classify c = .negativeOutput ∧ 0 ≤ c.wi ∧ c.wo < 0) ∨
    (classify c = .empty ∧ 0 ≤ c.wi ∧ 0 ≤ c.wo ∧ Empty c) ∨
    (classify c = .formatWidth ∧ 0 < c.wi ∧ 0 < c.wo ∧ (c.wi > 4096 ∨ c.wo > 4096)) ∨
    (classify c = .inputPoint ∧ (c.bi < 0 ∨ c.wi < c.bi)) ∨
    (classify c = .outputPoint ∧ (c.bo < 0 ∨ c.wo < c.bo)) ∨
    (classify c = .negativeLatency ∧ c.latency < 0) ∨
    (classify c = .productive ∧ Productive c) := by
  unfold classify Productive Empty
  split_ifs <;> simp only [false_and, true_and, or_false, false_or] <;> omega

theorem defaults_empty : Empty ({} : Config) ∧ classify ({} : Config) = .empty := by decide

def shift (c : Config) := c.bo - c.bi
def rounding (c : Config) : Prop := shift c < 0 ∧ c.quantization ≠ .truncate
instance (c : Config) : Decidable (rounding c) := by unfold rounding; infer_instance
def roundedWidth (c : Config) := max 2 (c.wi + shift c + 1)
def lost (c : Config) : Int :=
  if rounding c then roundedWidth c - c.wo else c.wi - c.wo + shift c
def sliceCount (c : Config) := (lost c + 1).toNat
def sourceWidth (c : Config) := if rounding c then roundedWidth c else c.wi

inductive Path | never | raw | direct | rounded deriving DecidableEq, Repr

def detector (c : Config) : Path :=
  if lost c ≤ 0 then .never else if shift c ≥ c.wo then .raw
  else if rounding c then .rounded else .direct

theorem integer_bits_exact (c : Config) :
    shift c = c.bo - c.bi ∧ roundedWidth c = max 2 (c.wi + (c.bo-c.bi) + 1) ∧
    lost c = (if c.bo < c.bi ∧ c.quantization ≠ .truncate then
      max 2 (c.wi + (c.bo-c.bi) + 1) - c.wo else (c.wi-c.bi) - (c.wo-c.bo)) ∧
    sliceCount c = (lost c + 1).toNat := by
  refine ⟨rfl,rfl,?_,rfl⟩
  unfold lost rounding roundedWidth shift
  simp only [sub_neg]
  split <;> first | rfl | omega

theorem format_arithmetic_exact (c : Config) (hp : Productive c) :
    -4096 ≤ shift c ∧ shift c ≤ 4096 ∧ -4095 ≤ c.wi - c.wo ∧ c.wi - c.wo ≤ 4095 ∧
    -4096 ≤ c.wi - c.wo + shift c ∧ c.wi - c.wo + shift c ≤ 4096 ∧
    (rounding c → 2 ≤ roundedWidth c ∧ roundedWidth c ≤ 4096) := by
  unfold Productive at hp
  unfold rounding roundedWidth shift
  omega

theorem detector_exact (c : Config) :
    (detector c = .never ↔ lost c ≤ 0) ∧
    (detector c = .raw ↔ 0 < lost c ∧ c.wo ≤ shift c) ∧
    (detector c = .direct ↔ 0 < lost c ∧ shift c < c.wo ∧ ¬rounding c) ∧
    (detector c = .rounded ↔ 0 < lost c ∧ shift c < c.wo ∧ rounding c) := by
  unfold detector
  split_ifs <;> simp_all

theorem productive_slice_bound (c : Config) (hp : Productive c)
    (h : detector c = .direct ∨ detector c = .rounded) :
    2 ≤ sliceCount c ∧ sliceCount c ≤ (sourceWidth c).toNat ∧
    (sourceWidth c).toNat - sliceCount c =
      (if rounding c then c.wo - 1 else c.wo - 1 - shift c).toNat := by
  rw [(detector_exact c).2.2.1, (detector_exact c).2.2.2] at h
  have := hp.2.1
  unfold sliceCount sourceWidth
  unfold lost at *
  split_ifs at * <;> omega

theorem all_fractional (c : Config) (hp : Productive c) (ho : c.bo = c.wo) :
    (detector c = .raw ↔ c.bi = 0) ∧
    ((detector c = .direct ∨ detector c = .rounded) →
      2 ≤ sliceCount c ∧ sliceCount c ≤ (sourceWidth c).toNat) := by
  refine ⟨?_, fun h => ⟨(productive_slice_bound c hp h).1,(productive_slice_bound c hp h).2.1⟩⟩
  rw [(detector_exact c).2.1]
  unfold Productive at hp
  unfold lost rounding shift
  split_ifs <;> omega

/-- Each constructor carries precisely the varying primitive parameters. -/
inductive Op where
  | input | output (port : Nat)
  | convert (width point : Int) (q : Quantization) (o : Overflow) (latency : Int)
  | reinterpret (point : Int)
  | never | constant (value : Int)
  | slice (count : Nat)
  | nonzero (latency : Int)
  | gt | lt | disjunction (latency : Int)
  deriving DecidableEq, Repr

inductive Id where
  | din | dout | of | convert | signed_input | rounded | never | zero | raw_input | nonzero
  | high_bits | signed_high | minus_one | too_high | too_low | overflow
  deriving DecidableEq, BEq, Repr

structure Node where
  id : Id
  op : Op
  position : List Nat
  deriving DecidableEq, Repr

abbrev Wire := Id × Id × Nat
structure Graph where
  nodes : List Node
  wires : List Wire
  deriving DecidableEq, Repr

def ports (c : Config) : List Node :=
  [⟨.din,.input,[50,108,80,122]⟩, ⟨.dout,.output 1,[530,108,560,122]⟩,
   ⟨.of,.output 2,[530,188,560,202]⟩,
   ⟨.convert,.convert c.wo c.bo c.quantization c.overflow c.latency,[275,100,320,130]⟩]

def dataWires : List Wire := [(.din,.convert,1),(.convert,.dout,1)]

def carry (c : Config) : List Node :=
  [⟨.signed_input,.reinterpret c.bi,[105,185,150,205]⟩,
   ⟨.rounded,.convert (roundedWidth c) c.bo c.quantization .wrap c.latency,[175,185,220,205]⟩]

def carryWires : List Wire := [(.din,.signed_input,1),(.signed_input,.rounded,1)]

def zeroNode : Node := ⟨.zero,.constant 0,[305,223,345,243]⟩

def high (n : Nat) (l : Int) : List Node :=
  [zeroNode, ⟨.high_bits,.slice n,[245,185,280,205]⟩,
   ⟨.signed_high,.reinterpret 0,[305,185,345,205]⟩,
   ⟨.minus_one,.constant (-1),[305,260,345,280]⟩,
   ⟨.too_high,.gt,[370,205,405,240]⟩, ⟨.too_low,.lt,[370,245,405,280]⟩,
   ⟨.overflow,.disjunction l,[445,215,485,260]⟩]

def highWires (src : Id) : List Wire :=
  [(src,.high_bits,1),(.high_bits,.signed_high,1),(.signed_high,.too_high,1),
   (.signed_high,.too_low,1),(.zero,.too_high,2),(.minus_one,.too_low,2),
   (.too_high,.overflow,1),(.too_low,.overflow,2),(.overflow,.of,1)]

def side (c : Config) : Path → Graph
  | .never => ⟨[⟨.never,.never,[415,182,470,208]⟩],[(.never,.of,1)]⟩
  | .raw => ⟨[zeroNode,⟨.raw_input,.reinterpret 0,[245,185,280,205]⟩,
              ⟨.nonzero,.nonzero c.latency,[415,182,470,208]⟩],
             [(.din,.raw_input,1),(.raw_input,.nonzero,1),(.zero,.nonzero,2),(.nonzero,.of,1)]⟩
  | .direct => ⟨high (sliceCount c) c.latency, highWires .din⟩
  | .rounded => ⟨carry c ++ high (sliceCount c) 0, carryWires ++ highWires .rounded⟩

def drawing (c : Config) (p : Path) : Graph :=
  ⟨ports c ++ (side c p).nodes, dataWires ++ (side c p).wires⟩

def generated (c : Config) : Graph :=
  if Empty c then ⟨[],[]⟩ else drawing c (detector c)

def elaborate (c : Config) : Except ConfigClass Graph :=
  match classify c with
  | .empty | .productive => .ok (generated c)
  | e => .error e

theorem elaborate_success_iff (c : Config) :
    (∃ g, elaborate c = .ok g) ↔ ResolvedDomain c := by
  unfold ResolvedDomain
  rw [← classify_empty_iff, ← classify_productive_iff]
  cases h : classify c <;> simp [elaborate,h]

theorem generated_empty (c : Config) (he : Empty c) : generated c = ⟨[],[]⟩ := by simp [generated,he]
theorem generated_nonempty (c : Config) (he : ¬Empty c) :
    generated c = drawing c (detector c) := by simp [generated,he]

theorem generated_productive (c : Config) (hp : Productive c) :
    generated c = drawing c (detector c) := generated_nonempty c (productive_not_empty c hp)

/-- A second, flat inventory, independent of all construction helpers. -/
def required (c : Config) (p : Path) : Graph :=
  let base : List Node := [
    ⟨.din,.input,[50,108,80,122]⟩,⟨.dout,.output 1,[530,108,560,122]⟩,
    ⟨.of,.output 2,[530,188,560,202]⟩,
    ⟨.convert,.convert c.wo c.bo c.quantization c.overflow c.latency,[275,100,320,130]⟩]
  let io : List Wire := [(.din,.convert,1),(.convert,.dout,1)]
  let z : Node := ⟨.zero,.constant 0,[305,223,345,243]⟩
  let tail := fun l => [z,⟨.high_bits,.slice (lost c + 1).toNat,[245,185,280,205]⟩,
    ⟨.signed_high,.reinterpret 0,[305,185,345,205]⟩,⟨.minus_one,.constant (-1),[305,260,345,280]⟩,
    ⟨.too_high,.gt,[370,205,405,240]⟩,⟨.too_low,.lt,[370,245,405,280]⟩,
    ⟨.overflow,.disjunction l,[445,215,485,260]⟩]
  let route : Id → List Wire := fun s => [(s,.high_bits,1),(.high_bits,.signed_high,1),
    (.signed_high,.too_high,1),(.signed_high,.too_low,1),(.zero,.too_high,2),(.minus_one,.too_low,2),
    (.too_high,.overflow,1),(.too_low,.overflow,2),(.overflow,.of,1)]
  match p with
  | .never => ⟨base ++ [⟨.never,.never,[415,182,470,208]⟩],io ++ [(.never,.of,1)]⟩
  | .raw => ⟨base ++ [z,⟨.raw_input,.reinterpret 0,[245,185,280,205]⟩,
                       ⟨.nonzero,.nonzero c.latency,[415,182,470,208]⟩],
             io ++ [(.din,.raw_input,1),(.raw_input,.nonzero,1),(.zero,.nonzero,2),(.nonzero,.of,1)]⟩
  | .direct => ⟨base ++ tail c.latency, io ++ route .din⟩
  | .rounded => ⟨base ++ [⟨.signed_input,.reinterpret c.bi,[105,185,150,205]⟩,
      ⟨.rounded,.convert (max 2 (c.wi + (c.bo-c.bi) + 1)) c.bo c.quantization .wrap c.latency,
        [175,185,220,205]⟩] ++ tail 0,
      io ++ [(.din,.signed_input,1),(.signed_input,.rounded,1)] ++ route .rounded⟩

theorem structure_exact (c : Config) (p : Path) : drawing c p = required c p := by cases p <;> rfl

theorem graph_exact (c : Config) : generated c =
    if c.wi = 0 ∨ c.wo = 0 then ⟨[],[]⟩ else required c (detector c) := by
  simp only [generated, Empty, structure_exact]

theorem public_ports (c : Config) (h : ¬Empty c) :
    (generated c).nodes.take 4 =
      [⟨.din,.input,[50,108,80,122]⟩,⟨.dout,.output 1,[530,108,560,122]⟩,
       ⟨.of,.output 2,[530,188,560,202]⟩,
       ⟨.convert,.convert c.wo c.bo c.quantization c.overflow c.latency,[275,100,320,130]⟩] ∧
    ((generated c).nodes.map Node.id).Nodup := by
  rw [generated_nonempty c h]
  cases detector c <;> constructor <;> first | rfl | simp [drawing,side,ports,carry,high,zeroNode]


/-- Ordered property pairs before Simulink's separate Position argument. -/
abbrev Recipe := String × List (String × String)

def Op.recipe : Op → Recipe
  | .input => ("built-in/inport",[("Port","1")])
  | .output p => ("built-in/outport",[("Port",toString p)])
  | .convert w p q o l => ("xbsIndex_r4/Convert",
      [("arith_type","Signed  (2's comp)"),("n_bits",toString w),("bin_pt",toString p),
       ("quantization",q.vendor),("overflow",o.vendor),("latency",toString l),("pipeline","on")])
  | .reinterpret p => ("xbsIndex_r4/Reinterpret",
      [("force_arith_type","on"),("arith_type","Signed  (2's comp)"),
       ("force_bin_pt","on"),("bin_pt",toString p)])
  | .never => ("xbsIndex_r4/Constant",[("gui_display_data_type","Boolean"),
      ("arith_type","Boolean"),("const","0"),("explicit_period","on"),("period","1")])
  | .constant z => ("xbsIndex_r4/Constant",[("gui_display_data_type","Fixed-point"),
      ("arith_type","Signed (2's comp)"),("const",toString z),("n_bits","2"),("bin_pt","0")])
  | .slice n => ("xbsIndex_r4/Slice",[("mode","Upper Bit Location + Width"),
      ("bit1","0"),("base1","MSB of Input"),("nbits",toString n)])
  | .nonzero l => ("xbsIndex_r4/Relational",[("mode","a!=b"),("latency",toString l)])
  | .gt => ("xbsIndex_r4/Relational",[("mode","a>b"),("latency","0")])
  | .lt => ("xbsIndex_r4/Relational",[("mode","a<b"),("latency","0")])
  | .disjunction l => ("xbsIndex_r4/Logical",[("precision","Full"),("inputs","2"),
      ("logical_function","OR"),("latency",toString l)])

def Id.label : Id → String
  | .din => "din"
  | .dout => "dout"
  | .of => "of"
  | .convert => "convert"
  | .signed_input => "signed_input"
  | .rounded => "rounded"
  | .never => "never"
  | .zero => "zero"
  | .raw_input => "raw_input"
  | .nonzero => "nonzero"
  | .high_bits => "high_bits"
  | .signed_high => "signed_high"
  | .minus_one => "minus_one"
  | .too_high => "too_high"
  | .too_low => "too_low"
  | .overflow => "overflow"

theorem parameters_exact (op : Op) : op.recipe =
    match op with
    | .input => ("built-in/inport",[("Port","1")])
    | .output p => ("built-in/outport",[("Port",toString p)])
    | .convert w p q o l => ("xbsIndex_r4/Convert",
        [("arith_type","Signed  (2's comp)"),("n_bits",toString w),("bin_pt",toString p),
         ("quantization",q.vendor),("overflow",o.vendor),("latency",toString l),("pipeline","on")])
    | .reinterpret p => ("xbsIndex_r4/Reinterpret",
        [("force_arith_type","on"),("arith_type","Signed  (2's comp)"),
         ("force_bin_pt","on"),("bin_pt",toString p)])
    | .never => ("xbsIndex_r4/Constant",[("gui_display_data_type","Boolean"),
        ("arith_type","Boolean"),("const","0"),("explicit_period","on"),("period","1")])
    | .constant z => ("xbsIndex_r4/Constant",[("gui_display_data_type","Fixed-point"),
        ("arith_type","Signed (2's comp)"),("const",toString z),("n_bits","2"),("bin_pt","0")])
    | .slice n => ("xbsIndex_r4/Slice",[("mode","Upper Bit Location + Width"),
        ("bit1","0"),("base1","MSB of Input"),("nbits",toString n)])
    | .nonzero l => ("xbsIndex_r4/Relational",[("mode","a!=b"),("latency",toString l)])
    | .gt => ("xbsIndex_r4/Relational",[("mode","a>b"),("latency","0")])
    | .lt => ("xbsIndex_r4/Relational",[("mode","a<b"),("latency","0")])
    | .disjunction l => ("xbsIndex_r4/Logical",[("precision","Full"),("inputs","2"),
        ("logical_function","OR"),("latency",toString l)]) := by
  cases op <;> rfl

theorem labels_exact : ([.din,.dout,.of,.convert,.signed_input,.rounded,.never,.zero,.raw_input,.nonzero,.high_bits,.signed_high,.minus_one,.too_high,.too_low,.overflow] : List Id).map Id.label =
    ["din","dout","of","convert","signed_input","rounded","never","zero","raw_input","nonzero","high_bits","signed_high","minus_one","too_high","too_low","overflow"] := rfl

theorem mode_tokens (q : Quantization) (o : Overflow) :
    (q.sourceToken,q.vendor,q.toFixed) = (match q with
      | .truncate => ("Truncate","Truncate",Fixed.Quant.truncate)
      | .nearestAway => ("Round  (unbiased: +/- Inf)","Round  (unbiased: +/- Inf)",.roundInf)
      | .nearestEven => ("Round  (unbiased: even values)","Round  (unbiased: Even Values)",.roundEven)) ∧
    (o.sourceToken,o.vendor,o.hardware) = (match o with
      | .wrap => ("Wrap","Wrap",Fixed.Ovf.wrap)
      | .saturate => ("Saturate","Saturate",.saturate)
      | .flagError => ("Error","Flag as error",.wrap)) := by
  cases q <;> cases o <;> exact ⟨rfl,rfl⟩

end Casper.ConvertOfFamily
