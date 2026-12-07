import Return.RouteSearch

open Return Return.Serial Return.RouteSearch

private def budgets := [4, 8, 11, 16, 24, 32]

private def compositeSquarefree (n : Nat) : Bool :=
  let trial := List.range' 2 (n.sqrt - 1)
  trial.any (fun k => n % k == 0) && !trial.any (fun k => n % (k * k) == 0)

private def sources (n : Nat) (p : Point) : List (Nat × Square) := Id.run do
  let mut here := p
  let mut found := []
  for d in List.range 32 do
    if let some sq := here.visit.square? then found := (d, sq) :: found
    if d + 1 < 32 then
      let some next := here.next? n | break
      here := next
  return found.reverse

private def row (n : Nat) (p : Point) (events : List (Nat × Square)) : IO String := do
  let mut results := []
  let mut properRoutes : List Route := []
  for (d, sq) in events do
    match reverseSquare n sq 64 with
    | .returned hit =>
      let word := List.replicate d Tick.advance ++ List.replicate hit.checks Tick.check
      unless linear n (.forward p) word == some (.finished sq hit) do
        throw (IO.userError s!"{n} F{sq.index}: execution disagrees with reverseSquare")
      results := s!"{d}:{hit.checks}:{hit.divisor}" :: results
      if proper n hit.divisor then properRoutes := (d, hit.checks, hit.divisor) :: properRoutes
    | .exhausted => results := s!"{d}:0:0" :: results
    | .invalid => throw (IO.userError s!"{n} F{sq.index}: invalid reversal")
  let ordered := properRoutes.reverse
  let mut counts := []
  for t in budgets do
    let (calls, route) := scan n p t
    unless route == ordered.find? (fun r => r.1 + r.2.1 ≤ t) do
      throw (IO.userError s!"{n} T={t}: scan disagrees with the source table")
    counts := toString calls :: counts
  return s!"{n} {p.visit.index} {String.intercalate "," results.reverse} {String.intercalate "," counts.reverse}"

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "expected the inclusive upper bound")
  let some limit := arg.toNat? | throw (IO.userError "expected a natural number")
  for n in List.range (limit + 1) do
    if n % 2 == 1 && compositeSquarefree n then
      if let some p := handoff? n then
        let events := sources n p
        if events.length ≥ 2 then IO.println (← row n p events)
