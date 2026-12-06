import Return.QueueWalk
import Return.CompositeKey

namespace Return.Resume

def noQueue : QueueRule Unit where
  write _ _ := none
  isMatch _ _ := false

inductive Stop where
  | factor (divisor : Nat)
  | period | bound | exhausted
  deriving Repr, DecidableEq

structure Checkpoints where
  saves : Nat
  restores : Nat
  deriving Repr, DecidableEq

structure Result where
  stop : Stop
  ticks : Nat
  /-- Completed attempts with square index, equality checks, and extracted divisor, in order. -/
  attempts : List (Nat × Nat × Nat)
  checkpoints : Checkpoints
  deriving Repr, DecidableEq

/-- Charge each save and restore separately from advances and equality checks. -/
def Result.cost (result : Result) (save restore : Nat) : Nat :=
  result.ticks + result.checkpoints.saves * save + result.checkpoints.restores * restore

/-- A trial reads the checkpoint. On a unit return the continuation uses
the original form, index, remaining forward allowance and queue. Saving and
restoring them is outside the advance/check clock. Invalid arithmetic
produces no timed result. -/
def play (rule : QueueRule α) (n : Nat) (reverseFuel : Nat := 64) : Option Result :=
  let d := radicand n
  run d.sqrt (cutoff d) (2 * cutoff d + 2) ⟨⟨1, initial n⟩, []⟩ 0 [] ⟨0, 0⟩
where
  run (s limit : Nat) : Nat → Arrival α → Nat → List (Nat × Nat × Nat) → Checkpoints → Option Result
    | 0, _, ticks, log, counts => some ⟨.bound, ticks, log, counts⟩
    | fuel + 1, cp, ticks, log, counts =>
      let v := cp.visit
      let test := v.square?
      let resume := fun spent attempts used =>
        if fuel = 0 then some ⟨.bound, spent, attempts, used⟩ else
          let queue := rule.depart limit v test cp.queue
          run s limit fuel ⟨⟨v.index + 1, advance s v.form⟩, queue⟩ (spent + 1) attempts used
      match test with
      | none => resume ticks log counts
      | some e =>
        match rule.action cp.queue e with
        | .period => some ⟨.period, ticks, log, counts⟩
        | .skip => resume ticks log counts
        | .turn =>
          let saved := {counts with saves := counts.saves + 1}
          match reverseSquare n e reverseFuel with
          | .exhausted => some ⟨.exhausted, ticks + reverseFuel, log, saved⟩
          | .invalid => none
          | .returned hit =>
            let spent := ticks + hit.checks
            let attempts := log ++ [(v.index, hit.checks, hit.divisor)]
            if proper n hit.divisor then some ⟨.factor hit.divisor, spent, attempts, saved⟩
            else if hit.divisor != 1 then none
            else if e.root = 1 then some ⟨.period, spent, attempts, saved⟩
            else resume spent attempts {saved with restores := counts.restores + 1}

theorem checkpointRace :
    play exactRule 25853 = some ⟨.factor 103, 57, [(38, 20, 103)], ⟨1, 0⟩⟩ ∧
    play noQueue 25853 = some ⟨.factor 103, 75, [(14, 8, 1), (24, 10, 1), (38, 20, 103)], ⟨3, 2⟩⟩ ∧
    play (encodedRule PrimeKey.compress) 25853 =
      some ⟨.factor 103, 112, [(54, 26, 1), (56, 31, 103)], ⟨2, 1⟩⟩ := by decide +kernel

theorem imperfectMemoryCost :
    (play (encodedRule PrimeKey.compress) 25853).map (·.ticks) =
      (play noQueue 25853).map (fun result => result.ticks + 37) := by
  rw [checkpointRace.2.2, checkpointRace.2.1]
  rfl

theorem checkpointPrices (save restore : Nat) :
    (play exactRule 25853).map (·.cost save restore) = some (57 + save) ∧
    (play noQueue 25853).map (·.cost save restore) = some (75 + 3 * save + 2 * restore) ∧
    (play (encodedRule PrimeKey.compress) 25853).map (·.cost save restore) =
      some (112 + 2 * save + restore) := by
  rw [checkpointRace.1, checkpointRace.2.1, checkpointRace.2.2]
  simp [Result.cost]

end Return.Resume
