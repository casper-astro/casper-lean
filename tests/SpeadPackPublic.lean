import CasperLean.Candidates

namespace Casper.SpeadPack.PublicClient

example (c : Config) (x : Nat → Input) (t : Nat) : output c x t = specification c x t :=
  full_contract c x t

example (p : Parameters) (g : Graph) := configuration_partition p g

example (c : Config) (x : Nat → Input) (t : Nat)
    (hs : PayloadService c x t) :
    ∃ u, (output c x u).origin = .payload (some t) ∧
      ∀ v, (output c x v).origin = .payload (some t) → v = u :=
  exactly_once_payload c x t hs

example (c : Config) (x : Nat → Input) (u v i j : Nat)
    (hu : (output c x u).origin = .payload (some i))
    (hv : (output c x v).origin = .payload (some j)) : u < v ↔ i < j :=
  payload_origin_order c x u v i j hu hv

example (c : Config) (length : Nat) (hc : Encodable c)
    (hl : 0 < length) (hcount : length ≤ c.counterModulus)
    (hvalue : length < 2 ^ c.valueBits) :=
  typed_finite_packet c length hc hl hcount hvalue

example (p : Parameters) (h : ParameterDomain p) (old : Graph)
    (hempty : old.ports = []) (latency : Nat) (mode : Narrowing) :=
  parameterized_initialization h old hempty latency mode

example (ids : List Int)
    (h : ∀ id ∈ ids, 0 ≤ id ∧ id < (2^64 : Nat)) :
    normalizeIds ids = some (ids.map Int.toNat) ∧
      (ids.map Int.toNat).map Int.ofNat = ids :=
  normalized_ids_exact ids h

example (p : Parameters) (g : Graph) (h : SourceLegal p)
    (hc : g.constants ≠ encodedIds p) :
    initializeResolved p g = .redrawn (redraw p) :=
  stale_constants_force_redraw p g h hc

example (c : Config) (x : Nat → Input) (epoch : Nat) :
    headerLow c x (epoch + 5) 4 =
      narrowedLength c ((x epoch).header 4 % 2 ^ c.valueBits) * 2 ^ c.padBits :=
  header_four_samples_current_epoch c x epoch

example (c : Config) (x : Nat → Input) (epoch : Nat)
    (hx : LegalInput c x) (hh : 4 ≤ c.headers)
    (hfit : (x epoch).header 4 < 2 ^ (c.valueBits - c.padBits)) :
    headerLow c x (epoch + 5) 4 = (x epoch).header 4 * 2 ^ c.padBits :=
  header_four_word_to_bytes c x epoch hx hh hfit

example (c : Config) (data : Nat → Nat) (headers : Nat → Nat → Nat)
    (hh : 4 ≤ c.headers) :
    (output c (operatingInput data headers) 7).origin = .item 4 (some 1) :=
  (operating_item_four c data headers hh).2.2

example (id : Nat) : idHigh32 id * 2^32 + idLow32 id = id :=
  split_id_reconstruct id

example (p : Parameters) (g : Graph) (a b : ByteExpression)
    (h : a.evaluated = b.evaluated) :
    initializeResolved (applyBytesExpression p a) g =
      initializeResolved (applyBytesExpression p b) g :=
  evaluated_bytes_expression_invariant p g a b h

example (expected : List String) (ports : List ScopedPortName) (parent : String) :
    leafLayoutMatches expected (reparentPorts parent ports) = leafLayoutMatches expected ports :=
  leaf_name_parent_invariant expected ports parent

example (c : Config) (hc : Encodable c) :
    Netlist.Complete c (Netlist.generated c) :=
  Netlist.encodable_generated_netlist_complete c hc

example (c : Config) (h : 5 ≤ c.headers) (i : Nat) (hi : 1 ≤ i)
    (hn : i ≤ c.headers) :
    Netlist.Reaches (Netlist.generated c) (.header i .input) (.fixed "data_out") :=
  Netlist.generated_header_reaches_output c h i hi hn

example (c : Config) (h : 5 ≤ c.headers) :=
  Netlist.generated_public_outputs_connected c h

end Casper.SpeadPack.PublicClient
