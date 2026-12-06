import Return.Walk

namespace Return

abbrev Entry := Nat × Nat

def queueEntry? (limit : Nat) (f : Form) : Option Entry :=
  let g := key f.q
  if 2 * g ≤ limit then some (g, f.p % g) else none

inductive ListRule where
  | literal
  | normalizedKeys
  deriving Repr, DecidableEq

/-- §3.5 tests the raw coefficient with a strict inequality. The comparison
variant stores keys under precisely the inclusive §3.3 enqueue condition. -/
def ListRule.coefficient? (rule : ListRule) (limit : Nat) (f : Form) : Option Nat :=
  match rule with
  | .literal =>
    let weight := if f.q % 2 = 0 then f.q else 2 * f.q
    if weight < limit then some f.q else none
  | .normalizedKeys => (queueEntry? limit f).map Prod.fst

structure Records where
  queue : List Entry
  coefficients : List Nat
  deriving Repr, DecidableEq

def Records.depart (records : Records) (limit : Nat) (rule : ListRule) (f : Form) : Records :=
  ⟨records.queue ++ (queueEntry? limit f).toList,
   records.coefficients ++ (rule.coefficient? limit f).toList⟩

def Square.lookupPair (e : Square) : Entry := (e.root, e.form.p % e.root)

/-- A miss preserves the queue. A hit removes everything through its first match. -/
def consume (queue : List Entry) (wanted : Entry) : List Entry :=
  match queue.dropWhile (· != wanted) with
  | [] => queue
  | _ :: suffix => suffix

structure Snapshot where
  square : Square
  ordinal : Nat
  records : Records
  deriving Repr, DecidableEq

private def collect (limit : Nat) (rule : ListRule) : List Visit → Nat → Records → List Snapshot
  | [], _, _ => []
  | v :: rest, ordinal, records =>
    match v.square? with
    | none => collect limit rule rest ordinal (records.depart limit rule v.form)
    | some e =>
      let after := { records with queue := consume records.queue e.lookupPair }
      ⟨e, ordinal, records⟩ ::
        collect limit rule rest (ordinal + 1) (after.depart limit rule v.form)

/-- Snapshot on arrival, then consume the match, then record the departing
form. Each observer below selects its own stopping point on this sequence. -/
def snapshots (n : Nat) (rule : ListRule := .literal) : List Snapshot :=
  collect (cutoff (radicand n)) rule (forward n) 1 ⟨[], []⟩

inductive Action where
  | turn | skip | period
  deriving Repr, DecidableEq

private def onLookup (hit : Bool) (r : Nat) : Action :=
  if hit then (if r = 1 then .period else .skip) else .turn

def Snapshot.queueAction (s : Snapshot) : Action :=
  onLookup (s.records.queue.contains s.square.lookupPair) s.square.root

def Snapshot.listAction (s : Snapshot) : Action :=
  onLookup (s.records.coefficients.contains s.square.root) s.square.root

end Return
