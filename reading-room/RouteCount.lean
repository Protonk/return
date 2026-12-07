import Return.Advice
import Return.DeadlinePrefix

open Return Return.Serial Return.DeadlineFamily

namespace ReadingRoom

/-- Count invocations of pay in linear, including the invocation which returns none. -/
private def calls (n : Nat) (cursor : Cursor) : List Tick → Nat
  | [] => 0
  | t :: rest => 1 + ((pay n cursor t).map fun next => calls n next rest).getD 0

/-- Count candidates and simulated transitions through the word actually selected.
    The loop order is the one in Serial.routes. -/
private def countOneSearch (side : Side) : Option (Nat × Nat × Nat × Nat) := Id.run do
  let n := input 999406 side
  let p := start 999406 side  -- ordinaryHandoff identifies this point with the handoff
  let budget := 11
  let chosen := selectRoute n p budget
  let mut candidates := 0
  let mut transitions := 0
  for d in List.range (budget + 1) do
    for c in List.range (budget - d + 1) do
      let word := List.replicate d Tick.advance ++ List.replicate c Tick.check
      candidates := candidates + 1
      transitions := transitions + calls n (.forward p) word
      if word == chosen then
        return some (d, c, candidates, transitions)
  return none

#guard countOneSearch .first == some (0, 11, 12, 66)
#guard countOneSearch .second == some (2, 9, 33, 152)

end ReadingRoom
