import Return.Handoff
import Return.Records

namespace Return.Clocked

inductive History where
  | n341 | n583
  deriving Repr, DecidableEq

def History.input : History → Nat
  | .n341 => 341
  | .n583 => 583

/-- Dido can read both clocks and both records' coefficients. N, the
initialization branch, Q̂ and the stored queue residues remain private. -/
structure Observation where
  index : Nat
  ordinal : Nat
  query : Query
  coefficients : List Nat
  keys : List Nat
  deriving Repr, DecidableEq

def observe (s : Snapshot) : Observation :=
  ⟨s.square.index, s.ordinal, s.square.form.query, s.records.coefficients,
   s.records.queue.map Prod.fst⟩

def firstReturn? (h : History) : Option (Snapshot × Symmetry) := do
  let s ← (snapshots h.input).head?
  let .returned hit := reverseSquare h.input s.square | none
  return (s, hit)

theorem firstSquarePair (h : History) : firstReturn? h = some (match h with
    | .n341 => (⟨⟨4, ⟨17, 23, 9⟩, 3⟩, 1, ⟨[(3, 2)], [6]⟩⟩, ⟨1, 26, 26, 2, 1⟩)
    | .n583 => (⟨⟨4, ⟨6, 23, 9⟩, 3⟩, 1, ⟨[(3, 1)], [6]⟩⟩, ⟨4, 11, 11, 22, 11⟩)) := by
  cases h <;> decide +kernel

theorem sameObservation (h : History) :
    (firstReturn? h).map (fun (s, _) => observe s) = some ⟨4, 1, (23, 9), [6], [3]⟩ ∧
    (firstReturn? h).map (fun (s, _) => s.listAction) = some .turn := by
  rw [firstSquarePair]
  cases h <;> decide

def writesThree (limit : Nat) (v : Visit) : Bool :=
  (queueEntry? limit v.form).any (·.1 == 3)

/-- Across the three departures before F₄, save the residue bit whenever
the exact queue writes key 3. Each history makes just one such write. -/
def savedBit (h : History) : Bool :=
  let writes := writesThree (cutoff (radicand h.input))
  ((forward h.input).take 3).foldl
    (fun bit v => if writes v then Handoff.residueBit v.form else bit) false

theorem earlierDeparture (h : History) :
    ((forward h.input).take 3).filter (writesThree (cutoff (radicand h.input))) =
      [match h with
       | .n341 => ⟨1, ⟨1, 26, 6⟩⟩
       | .n583 => ⟨3, ⟨37, 19, 6⟩⟩] := by
  cases h <;> decide +kernel

def Correct {M : Type u} (send : History → M) (decode : M → Observation → Bool) : Prop :=
  ∀ h, match firstReturn? h with
    | some (s, hit) => decode (send h) (observe s) = proper h.input hit.divisor
    | none => False

/-- Even with the index, ordinal, literal list and exact keys, a correct
receiver needs different messages. The bit from the earlier departure suffices. -/
theorem clockedHandoff :
    Correct savedBit (fun bit obs => Handoff.decodeBit bit obs.query) ∧
    ∀ {M : Type u} (send : History → M) (decode : M → Observation → Bool),
      Correct send decode → send .n341 ≠ send .n583 := by
  constructor
  · intro h
    rw [firstSquarePair]
    cases h <;> decide +kernel
  · intro M send decode correct same
    have skip := correct .n341
    have turn := correct .n583
    simp only [firstSquarePair] at skip turn
    change decode (send .n341) ⟨4, 1, (23, 9), [6], [3]⟩ = false at skip
    change decode (send .n583) ⟨4, 1, (23, 9), [6], [3]⟩ = true at turn
    rw [same, turn] at skip
    contradiction

end Return.Clocked
