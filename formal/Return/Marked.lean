import Return.QueueWalk
import Return.PrimeKey

namespace Return.Marked

/-- The auditor tags a write with its form index. Tags do not affect lookup. -/
def taggedRule : QueueRule (Nat × Entry) where
  write limit v := (queueEntry? limit v.form).map (v.index, ·)
  isMatch q stored := stored.2 == q

def atIndex? (i : Nat) := (arrivals taggedRule 105353).find? (·.visit.index == i)

/-- Erasing the departure tags gives the ordinary walk, including its stop. -/
theorem ordinaryTrace :
    (arrivals taggedRule 105353).map (fun a => (⟨a.visit, a.queue.map Prod.snd⟩ : Arrival Entry)) =
      arrivals exactRule 105353 := by decide +kernel

inductive Label where
  | one | four | eleven | fourteen
  deriving DecidableEq, Repr

def Label.departure : Label → Nat
  | .one => 32 | .four => 35 | .eleven => 52 | .fourteen => 55

def Label.testIndex : Label → Nat
  | .one => 60 | .four => 68 | .eleven => 94 | .fourteen => 102

structure Test where
  query : Query
  firstDeparture : Nat
  hit : Symmetry
  deriving Repr, DecidableEq

def test? (choice : Label) : Option Test := do
  let a ← atIndex? choice.testIndex
  let e ← a.visit.square?
  let first ← a.queue.find? (taggedRule.isMatch e.lookupPair)
  let .returned hit := reverseSquare 105353 e | none
  return ⟨e.form.query, first.1, hit⟩

theorem liveAt59 : (atIndex? 59).map (·.queue) =
    some [(32, (15, 1)), (35, (15, 4)), (52, (15, 11)), (55, (15, 14))] := by decide +kernel

theorem fourTests (c : Label) : test? c = some (match c with
    | .one => ⟨(391, 225), 32, ⟨32, 459, 459, 1, 1⟩⟩
    | .four => ⟨(409, 225), 35, ⟨35, 459, 459, 1, 1⟩⟩
    | .eleven => ⟨(266, 225), 52, ⟨46, 458, 458, 2, 1⟩⟩
    | .fourteen => ⟨(284, 225), 55, ⟨49, 458, 458, 2, 1⟩⟩) := by
  cases c <;> decide +kernel

def Correct {M : Type u} (send : Label → M) (decode : M → Query → Bool) : Prop :=
  ∀ mark choice, match test? choice with
    | none => False
    | some t => decode (send mark) t.query = (t.firstDeparture == mark.departure)

def signs15 (p : Nat) : Bool × Bool :=
  (PrimeKey.upperHalf 3 (p % 3), PrimeKey.upperHalf 5 (p % 5))

def sendMark (m : Label) : Bool × Bool :=
  let v := (forward 105353)[m.departure - 1]'(by cases m <;> decide +kernel)
  signs15 v.form.p

theorem fourMessages :
    [sendMark .one, sendMark .four, sendMark .eleven, sendMark .fourteen] =
      [(false, false), (false, true), (true, false), (true, true)] := by decide +kernel

theorem identifyMarked :
    Correct sendMark (fun msg q => msg == signs15 q.1) ∧
    ∀ {M : Type u} (send : Label → M) (decode : M → Query → Bool),
      Correct send decode → ∀ a b, send a = send b → a = b := by
  constructor
  · intro m c
    rw [fourTests]
    cases m <;> cases c <;> decide +kernel
  · intro M send decode correct a b same
    have yes := correct a a
    have other := correct b a
    rw [fourTests, same] at yes
    rw [fourTests] at other
    cases a <;> cases b <;> first | rfl | (simp [Label.departure] at yes other; simp [yes] at other)

def skipAll (_ : Unit) (_ : Query) : Bool := false

theorem turnNeedsNoBits (c : Label) :
    (test? c).map (fun t => (skipAll () t.query, proper 105353 t.hit.divisor)) = some (false, false) := by
  rw [fourTests]
  cases c <;> decide

end Return.Marked
