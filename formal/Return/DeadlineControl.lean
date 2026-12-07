import Return.Deadline

namespace Return.Deadline.Control
open Serial

inductive History where
  | n48297 | n65255
  deriving Repr, DecidableEq

def History.input : History → Nat
  | .n48297 => 48297
  | .n65255 => 65255

def startPoint (h : History) : Point :=
  let prevQ := match h with | .n48297 => 338 | .n65255 => 79
  ⟨⟨14, ⟨prevQ, 236, 121⟩⟩, 1, ⟨[], []⟩⟩

theorem controlHandoff (h : History) :
    (eligibleSquares h.input).head? = some ⟨14, (startPoint h).visit.form, 11⟩ ∧
    handoff? h.input = some (startPoint h) := by
  cases h <;> decide +kernel

theorem controlSquares (h : History) : candidates h.input (startPoint h) 8 = (match h with
    | .n48297 => [
        ⟨0, 14, (236, 121), .returned ⟨4, 306, 306, 6, 3⟩⟩,
        ⟨8, 22, (288, 25), .returned ⟨10, 306, 306, 51, 51⟩⟩]
    | .n65255 => [
        ⟨0, 14, (236, 121), .returned ⟨8, 155, 155, 155, 155⟩⟩,
        ⟨2, 16, (248, 121), .returned ⟨5, 255, 255, 5, 5⟩⟩]) := by
  cases h <;> decide +kernel

theorem squareAtSixteen (h : History) :
    (forwardAt h.input 2 (startPoint h)).map (fun p => (p.visit.index, p.visit.square?.isSome)) =
      some (16, h == .n65255) := by
  cases h <;> decide +kernel

/-- Save, advance twice, then ask just whether this arrival is a square.
The rest of the policy performs reverse equality checks. -/
def probe (_ : Unit) : List View → Command
  | [_] => .save
  | [_, _] | [_, _, _] => .pay .advance
  | [.forward f, _, _, _] => if f.root.isSome then .pay .check else .restore 0
  | _ => .pay .check

theorem probeReceipts (h : History) : receipt h.input (probe ()) 8 = some (match h with
    | .n48297 => ⟨14, 4, 3, 6, ⟨1, 1⟩⟩
    | .n65255 => ⟨16, 5, 5, 7, ⟨1, 0⟩⟩) := by
  cases h <;> decide +kernel

theorem probePrices (save restore : Nat) :
    (play 48297 (probe ()) 8).map (·.price save restore) = some (6 + save + restore) ∧
    (play 65255 (probe ()) 8).map (·.price save restore) = some (7 + save) := by
  exact ⟨by simpa [History.input] using priceOfReceipt (probeReceipts .n48297) save restore,
    by simpa [History.input] using priceOfReceipt (probeReceipts .n65255) save restore⟩

theorem zeroBitsAtSeven (h : History) : WinsOn h.input 7 (probe ()) :=
  winsOfReceipt (probeReceipts h) (by cases h <;> decide)

/-- On the second input even an informed schedule requires seven ticks. -/
theorem controlDeadline (t : Nat) :
    (∃ rule : Controller Unit, ∀ h : History, WinsOn h.input t (rule ())) ↔ 7 ≤ t := by
  constructor
  · rintro ⟨rule, wins⟩
    apply Nat.le_of_not_lt
    intro early
    obtain ⟨steps, s, e, hit, played, finish, _, time⟩ := wins .n65255
    have ran : run History.n65255.input (rule ()) steps
        (.start History.n65255.input (startPoint .n65255)) = some s := by
      simpa [play, (controlHandoff .n65255).2] using played
    obtain ⟨d, q, there, eligible, _, returned, sub⟩ := factorRoute ran finish
    have clock : d + hit.checks ≤ s.paid.length := by simpa using sub.length_le
    have work := workInWindow (horizon := 8) (by omega) (by omega) there eligible returned
    rw [controlSquares] at work
    simp [Candidate.work?] at work
    omega
  · intro le
    refine ⟨probe, fun h => ?_⟩
    obtain ⟨steps, s, e, hit, ran, finish, factor, time⟩ := zeroBitsAtSeven h
    exact ⟨steps, s, e, hit, ran, finish, factor, Nat.le_trans time le⟩

/-- The first public view selects the immediate turn at 310 and the next square at 255. -/
def byOpeningRoot (_ : Unit) (views : List View) : Command :=
  match views.getLast? with
  | some (.forward first) => registered (first.sqrt == 310) views
  | _ => .pay .check

theorem openingRoots (h : History) :
    (handoff? h.input).map (fun p => (publicForm h.input p).sqrt) =
      some (match h with | .n48297 => 310 | .n65255 => 255) := by
  cases h <;> decide +kernel

theorem openingRootReceipts :
    receipt 48297 (byOpeningRoot ()) 4 = some ⟨14, 4, 3, 4, ⟨0, 0⟩⟩ ∧
    receipt 65255 (byOpeningRoot ()) 7 = some ⟨16, 5, 5, 7, ⟨0, 0⟩⟩ := by decide +kernel

end Return.Deadline.Control
