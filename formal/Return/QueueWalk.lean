import Return.Records

namespace Return

/-- The write sees the departing visit. The lookup sees one stored value and
the current public lookup pair. -/
structure QueueRule (α : Type) where
  write : Nat → Visit → Option α
  isMatch : α → Entry → Bool

def encodedRule {α : Type} [BEq α] (encode : Entry → α) : QueueRule α where
  write limit v := (queueEntry? limit v.form).map encode
  isMatch a q := a == encode q

def exactRule : QueueRule Entry := encodedRule id

def consumeBy {α : Type} (queue : List α) (isMatch : α → Bool) : List α :=
  match queue.dropWhile (fun a => !isMatch a) with
  | [] => queue
  | _ :: tail => tail

theorem consumeBy_eq {α : Type} [BEq α] (queue : List α) (wanted : α) :
    consumeBy queue (· == wanted) = consume queue wanted := rfl

structure Arrival (α : Type) where
  visit : Visit
  queue : List α
  deriving Repr, DecidableEq

def QueueRule.action (rule : QueueRule α) (queue : List α) (e : Square) : Action :=
  onLookup ((queue.findIdx? (rule.isMatch · e.lookupPair)).isSome) e.root

/-- Consume at the current square, then append the write from this form. -/
def QueueRule.depart (rule : QueueRule α) (limit : Nat) (v : Visit)
    (test : Option Square) (queue : List α) : List α :=
  let after := match test with
    | none => queue
    | some e => consumeBy queue (rule.isMatch · e.lookupPair)
  after ++ (rule.write limit v).toList

/-- Ordinary run. Include the first turn or period stop, and store only the
rule's own entries between advances. The arrival list is an audit trace. -/
def arrivalsFrom (rule : QueueRule α) (limit : Nat) : List Visit → List α → List (Arrival α)
  | [], _ => []
  | v :: rest, queue =>
    let test := v.square?
    ⟨v, queue⟩ :: (if test.any (fun e => rule.action queue e != .skip) then []
      else arrivalsFrom rule limit rest (rule.depart limit v test queue))

def arrivals (rule : QueueRule α) (n : Nat) : List (Arrival α) :=
  arrivalsFrom rule (cutoff (radicand n)) (forward n) []

end Return
