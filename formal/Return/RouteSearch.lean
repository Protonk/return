import Return.DeadlinePrefix
import Return.RouteCertificate

namespace Return.RouteSearch
open Serial

/-- Simulate a single reversal, stopping on its first symmetry or the deadline.
    Count actual calls to pay, including a call returning none. -/
def trySource (n : Nat) : Nat → Cursor → Nat × Option Symmetry
  | 0, _ => (0, none)
  | fuel + 1, cursor =>
    match pay n cursor .check with
    | some (.finished _ hit) => (1, if proper n hit.divisor then some hit else none)
    | some (.back e c f) =>
      let (calls, hit) := trySource n fuel (.back e c f)
      (calls + 1, hit)
    | _ => (1, none)

abbrev Route := Nat × Nat × Nat  -- advances, checks, divisor

/-- Share the forward prefix. A later square needs at least one remaining check.
    The public period and cutoff tests avoid attempting a blocked advance. -/
def scan (n : Nat) (p : Point) (budget : Nat) : Nat × Option Route := Id.run do
  let mut here := p
  let mut calls := 0
  for d in List.range budget do
    if here.visit.square?.isSome then
      let (spent, result) := trySource n (budget - d) (.forward here)
      calls := calls + spent
      if let some hit := result then
        return (calls, some (d, hit.checks, hit.divisor))
    if d + 1 < budget then
      if !(publicForm n here).canAdvance then return (calls, none)
      calls := calls + 1
      let some (.forward next) := pay n (.forward here) .advance | return (calls, none)
      here := next
  return (calls, none)

open DeadlineFamily Certificate

/-- The one paid forward observation on every lift separates the two sides. -/
theorem probeResidue (j : Nat) (h : Side) :
    ∃ p, pay (input j h) (.forward (start j h)) .advance = some (.forward p) ∧
      (publicForm (input j h) p).query.2 % 8 = (if h == .first then 2 else 6) := by
  obtain ⟨p, step, at21⟩ := advanceSegment j h (i := 20) 1 (p := start j h)
    rfl (by decide) (by decide)
  have moved : (start j h).next? (input j h) = some p := by simpa [forwardAt] using step
  refine ⟨p, by simp [pay, moved], ?_⟩
  change p.visit.form.q % 8 = _
  rw [at21]
  change Poly.eval j (row h 21).q % 8 = _
  cases h with
  | first => exact Poly.residue_sound (by decide +kernel : Poly.residue 8 2 (row .first 21).q = true) j
  | second => exact Poly.residue_sound (by decide +kernel : Poly.residue 8 6 (row .second 21).q = true) j

theorem routeAfterProbe (j : Nat) (h : Side) :
    ∃ p, pay (input j h) (.forward (start j h)) .advance = some (.forward p) ∧
      let side : Side := if (publicForm (input j h) p).query.2 % 8 = 2 then .first else .second
      linear (input j h) (.forward (start j h)) (winningTicks side) =
        some (.finished (source j (best h)) (hit j (best h))) := by
  obtain ⟨p, moved, bit⟩ := probeResidue j h
  refine ⟨p, moved, ?_⟩
  dsimp only
  cases h <;> simp only [bit] <;> exact winningPath _ _

theorem inputResidue (j : Nat) (h : Side) :
    input j h % 8 = (if h == .first then 3 else 7) := by
  cases h with
  | first => exact Poly.residue_sound (by decide +kernel : Poly.residue 8 3 (inputPoly .first) = true) j
  | second => exact Poly.residue_sound (by decide +kernel : Poly.residue 8 7 (inputPoly .second) = true) j

def onExample10 (side : Side) : Nat × Option (Nat × Nat) :=
  let n := input 999406 side
  let (calls, route) := scan n (start 999406 side) 11
  (calls, route.map fun r => (r.1, r.2.1))

theorem sharedExample10 :
    onExample10 .first = (11, some (0, 11)) ∧ onExample10 .second = (22, some (2, 9)) := by
  decide +kernel

structure ProbeRows where
  index : Nat
  query : Query
  nextQ : Nat
  rows : List (Nat × Option (Nat × Nat))
  deriving Repr, DecidableEq

/-- Every eligible source in the deadline window, including a possible period. -/
def rowsAfterProbe (n budget : Nat) : Option ProbeRows := do
  let p ← handoff? n
  let q ← p.next? n
  return ⟨p.visit.index, p.visit.form.query, (publicForm n q).query.2,
    (Deadline.candidates n p budget).map fun row => (row.index,
      match row.returns with
      | .returned hit => some (hit.checks, hit.divisor)
      | _ => none)⟩

theorem offFamily :
    53 * 227 = 12031 ∧ rowsAfterProbe 12031 11 =
      some ⟨20, (104, 9), 158, [(20, some (11, 53)), (24, some (10, 1))]⟩ := by
  decide +kernel

/-- The same symmetry registers reached from the first two eligible sources. -/
theorem sameSymmetry473 :
    ((eligibleSquares 473).take 2).map (fun e => (e.index, reverseSquare 473 e)) =
      [(6, .returned ⟨4, 22, 22, 22, 11⟩), (12, .returned ⟨6, 22, 22, 22, 11⟩)] := by
  decide +kernel

/-- Extending the reduction beyond Serial's first hit reaches a different symmetry. -/
theorem pastUnit77 :
    let e : Square := ⟨8, ⟨6, 10, 9⟩, 3⟩
    e ∈ eligibleSquares 77 ∧ inverseRoot? 77 e = some ⟨3, 10, 18⟩ ∧
    reverseSquare 77 e 7 = .returned ⟨3, 12, 12, 2, 1⟩ ∧
    (List.range 6).foldl (fun f _ => advance 12 f) ⟨3, 10, 18⟩ = ⟨3, 11, 11⟩ ∧
    reverseStep 77 154 12 ⟨3, 11, 11⟩ = .symmetry 11 11 11 11 := by
  decide +kernel

def start13207 : Point := ⟨⟨6, ⟨86, 79, 81⟩⟩, 1, ⟨[(9, 7)], [18]⟩⟩

theorem queue13207 :
    ((snapshots 13207).take 3).map (fun v => (v.square.index, v.square.lookupPair, v.queueAction)) =
      [(6, (9, 7), .skip), (24, (3, 2), .turn), (28, (3, 1), .turn)] ∧
    (exactPrefix 13207).map (·.square.index) = [6, 24] := by
  decide +kernel

theorem rows13207 :
    handoff? 13207 = some start13207 ∧ Deadline.candidates 13207 start13207 32 =
      [⟨0, 6, (79, 81), .returned ⟨2, 113, 113, 2, 1⟩⟩,
       ⟨18, 24, (110, 9), .returned ⟨16, 47, 47, 94, 47⟩⟩,
       ⟨22, 28, (106, 9), .returned ⟨10, 94, 94, 47, 47⟩⟩] := by
  decide +kernel

def ticks13207 := List.replicate 22 Tick.advance ++ List.replicate 10 Tick.check

theorem route13207 :
    scan 13207 start13207 32 = (48, some (22, 10, 47)) ∧
    linear 13207 (.forward start13207) ticks13207 =
      some (.finished ⟨28, ⟨219, 106, 9⟩, 3⟩ ⟨10, 94, 94, 47, 47⟩) := by
  decide +kernel

/-- Every serial win, including one with opaque checkpoints, has this paid trace. -/
theorem forced13207 {choose : List View → Command} {steps : Nat} {s : Session}
    {e : Square} {hit : Symmetry} (played : play 13207 choose steps = some s)
    (finish : s.walker.active = .finished e hit) (factor : proper 13207 hit.divisor = true)
    (deadline : s.paid.length ≤ 32) :
    e.index = 28 ∧ hit.divisor = 47 ∧ s.paid = ticks13207 := by
  rw [play, rows13207.1] at played
  obtain ⟨d, q, path, square, idx, ret, sub⟩ := factorRoute played finish
  have clock : d + hit.checks ≤ s.paid.length := by simpa using sub.length_le
  have longer := reverseSquare_moreFuel ret (64 - hit.checks)
  rw [show hit.checks + (64 - hit.checks) = 64 by omega] at longer
  have member : (⟨d, e.index, e.form.query, .returned hit⟩ : Deadline.Candidate) ∈
      Deadline.candidates 13207 start13207 32 :=
    List.mem_filterMap.mpr ⟨d, List.mem_range.mpr (by omega), by simp [path, square, longer]⟩
  rw [rows13207.2] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false, Deadline.Candidate.mk.injEq,
    Reversal.returned.injEq] at member
  rcases member with ⟨_, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨rfl, at28, _, rfl⟩
  · contradiction
  · simp at clock; omega
  · exact ⟨at28, rfl, (sub.eq_of_length_le (by simpa [ticks13207] using deadline)).symm⟩

end Return.RouteSearch
