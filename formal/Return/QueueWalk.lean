import Return.Records

namespace Return

/-- The write sees the departing visit. The lookup sees one stored value and
the current public lookup pair. -/
structure QueueRule (α : Type) where
  write : Nat → Visit → Option α
  isMatch : Entry → α → Bool

def encodedRule {α : Type} [BEq α] (encode : Entry → α) : QueueRule α where
  write limit v := (queueEntry? limit v.form).map encode
  isMatch q :=
    let wanted := encode q
    fun a => a == wanted

def exactRule : QueueRule Entry := encodedRule id

theorem consumeBy_eq {α : Type} [BEq α] (queue : List α) (wanted : α) :
    consumeBy queue (· == wanted) = consume queue wanted := rfl

structure Arrival (α : Type) where
  visit : Visit
  queue : List α
  deriving Repr, DecidableEq

def QueueRule.action (rule : QueueRule α) (queue : List α) (e : Square) : Action :=
  onLookup ((queue.findIdx? (rule.isMatch e.lookupPair)).isSome) e.root

/-- Consume at the current square, then append the write from this form. -/
def QueueRule.depart (rule : QueueRule α) (limit : Nat) (v : Visit)
    (test : Option Square) (queue : List α) : List α :=
  let after := match test with
    | none => queue
    | some e => consumeBy queue (rule.isMatch e.lookupPair)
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

theorem exactAction (q : List Entry) (e : Square) :
    exactRule.action q e = onLookup (q.contains e.lookupPair) e.root := by
  unfold QueueRule.action
  rw [List.findIdx?_isSome]
  apply congrArg (onLookup · e.root)
  apply Bool.eq_iff_iff.mpr
  simp [exactRule, encodedRule, List.any_eq_true]

def squareQueue? (a : Arrival α) : Option (Square × List α) :=
  a.visit.square?.map (·, a.queue)

/-- The ordinary exact machine produces the established pre-query snapshots
up to and including its first stop. -/
theorem exactArrivals (n : Nat) :
    (arrivals exactRule n).filterMap squareQueue? =
      (exactPrefix n).map (fun s => (s.square, s.records.queue)) := by
  exact scan (cutoff (radicand n)) (forward n) 1 ⟨[], []⟩
where
  scan (limit : Nat) (vs : List Visit) (i : Nat) (records : Records) :
      (arrivalsFrom exactRule limit vs records.queue).filterMap squareQueue? =
      (exactPrefix.throughStop (collectSnapshots limit .literal vs i records)).map
        (fun s => (s.square, s.records.queue)) := by
    induction vs generalizing i records with
    | nil => rfl
    | cons v rest ih =>
      simp only [arrivalsFrom, collectSnapshots]
      cases tested : v.square? with
      | none =>
        simp only [squareQueue?, tested, Option.any_none, Bool.false_eq_true, if_false,
          List.filterMap_cons, Option.map_none]
        simpa [QueueRule.depart, exactRule, encodedRule, Records.depart] using
          ih i (records.depart limit .literal v.form)
      | some e =>
        simp only [exactPrefix.throughStop, List.filterMap_cons, squareQueue?, tested, Option.map_some,
          Option.any_some, exactAction, Snapshot.queueAction]
        by_cases skip : onLookup (records.queue.contains e.lookupPair) e.root = .skip
        · simp at skip
          simp [skip]
          let after := { records with queue := consume records.queue e.lookupPair }
          simpa [QueueRule.depart, exactRule, encodedRule, consumeBy_eq, Records.depart, after] using
            ih (i+1) (after.depart limit .literal v.form)
        · simp at skip
          simp [skip]

end Return
