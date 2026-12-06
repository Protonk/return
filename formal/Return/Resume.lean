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

structure Result where
  stop : Stop
  ticks : Nat
  /-- Completed attempts with square index, equality checks, and extracted divisor, in order. -/
  attempts : List (Nat × Nat × Nat)
  deriving Repr, DecidableEq

/-- A trial reads the checkpoint. On a unit return the continuation uses
the original form, index, remaining forward allowance and queue. Saving and
restoring them is outside the advance/check clock. Invalid arithmetic
produces no timed result. -/
def play (rule : QueueRule α) (n : Nat) (reverseFuel : Nat := 64) : Option Result :=
  let d := radicand n
  run d.sqrt (cutoff d) (2 * cutoff d + 2) ⟨⟨1, initial n⟩, []⟩ 0 []
where
  run (s limit : Nat) : Nat → Arrival α → Nat → List (Nat × Nat × Nat) → Option Result
    | 0, _, ticks, log => some ⟨.bound, ticks, log⟩
    | fuel + 1, cp, ticks, log =>
      let v := cp.visit
      let test := v.square?
      let resume := fun spent attempts =>
        if fuel = 0 then some ⟨.bound, spent, attempts⟩ else
          let queue := rule.depart limit v test cp.queue
          run s limit fuel ⟨⟨v.index + 1, advance s v.form⟩, queue⟩ (spent + 1) attempts
      match test with
      | none => resume ticks log
      | some e =>
        match rule.action cp.queue e with
        | .period => some ⟨.period, ticks, log⟩
        | .skip => resume ticks log
        | .turn =>
          match reverseSquare n e reverseFuel with
          | .exhausted => some ⟨.exhausted, ticks + reverseFuel, log⟩
          | .invalid => none
          | .returned hit =>
            let spent := ticks + hit.checks
            let attempts := log ++ [(v.index, hit.checks, hit.divisor)]
            if proper n hit.divisor then some ⟨.factor hit.divisor, spent, attempts⟩
            else if hit.divisor != 1 then none
            else if e.root = 1 then some ⟨.period, spent, attempts⟩
            else resume spent attempts

theorem checkpointRace :
    play exactRule 25853 = some ⟨.factor 103, 57, [(38,20,103)]⟩ ∧
    play noQueue 25853 = some ⟨.factor 103, 75, [(14,8,1), (24,10,1), (38,20,103)]⟩ ∧
    play (encodedRule PrimeKey.compress) 25853 =
      some ⟨.factor 103, 112, [(54,26,1), (56,31,103)]⟩ := by decide +kernel

theorem imperfectMemoryCost :
    (play (encodedRule PrimeKey.compress) 25853).map (·.ticks) =
      (play noQueue 25853).map (fun result => result.ticks + 37) := by
  rw [checkpointRace.2.2, checkpointRace.2.1]
  rfl

end Return.Resume
