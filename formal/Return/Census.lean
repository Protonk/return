import Return.Records

namespace Return

structure Counts where
  inputs : Nat
  queries : Nat
  misses : List (Nat × Nat)
  deriving Repr, DecidableEq

/-- Audit the last common query too. A period hit is a non-turn, but it
ends the run. Every visited square must complete its independent reversal. -/
private def auditPrefix (n : Nat) : List Snapshot → Counts → Option Counts
  | [], counts => some counts
  | s :: rest, counts => do
    let .returned hit := reverseSquare n s.square | none
    let exact := s.queueAction
    let listed := s.listAction
    let missed := exact == .turn && listed != .turn && proper n hit.divisor
    let next := { counts with
      queries := counts.queries + 1
      misses := if missed then counts.misses ++ [(n, s.square.index)] else counts.misses }
    if exact == .skip && listed == .skip then auditPrefix n rest next else some next

/-- Odd n from 3 through the inclusive bound. Test every k from 2 through
⌊√n⌋ for divisibility by k², including the endpoint for perfect squares. -/
def oddSquarefreeInputs (upper : Nat) : List Nat :=
  (List.range' 3 ((upper - 1) / 2) 2).filter fun n =>
    (List.range' 2 (n.sqrt - 1)).all fun k => n % (k * k) != 0

def census (upper : Nat) (rule : ListRule := .literal) : Option Counts :=
  (oddSquarefreeInputs upper).foldlM (init := ⟨0, 0, []⟩) fun counts n =>
    auditPrefix n (snapshots n rule) { counts with inputs := counts.inputs + 1 }

theorem literalCensus : census 1000 = some
    ⟨403, 472, [(259, 6), (403, 6), (671, 4), (703, 4), (781, 6)]⟩ := by
  decide +kernel

theorem normalizedFirstMiss :
    (census 1000 .normalizedKeys).bind (·.misses.head?) = some (115, 4) := by
  decide +kernel

end Return
