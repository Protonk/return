import Return.SerialBounds

namespace Return.Deadline
open Serial

/-- The audit includes every eligible source in the interval, retaining
exhaustion or invalid arithmetic if either occurs. -/
structure Candidate where
  advances : Nat
  index : Nat
  query : Query
  returns : Reversal
  deriving Repr, DecidableEq

def candidates (n : Nat) (p : Point) (horizon : Nat) : List Candidate :=
  (List.range (horizon + 1)).filterMap fun d => do
    let q ← forwardAt n d p
    let e ← q.visit.square?
    return ⟨d, e.index, e.form.query, reverseSquare n e⟩

def Candidate.work? (c : Candidate) : Option (Nat × Nat) :=
  match c.returns with
  | .returned hit => some (c.advances, hit.checks)
  | _ => none

theorem workInWindow {n d horizon : Nat} {p q : Point} {e : Square} {hit : Symmetry}
    (within : d ≤ horizon) (checks : hit.checks ≤ 64) (reached : forwardAt n d p = some q)
    (eligible : q.visit.square? = some e) (returned : reverseSquare n e hit.checks = .returned hit) :
    (d, hit.checks) ∈ (candidates n p horizon).filterMap Candidate.work? := by
  have more := reverseSquare_moreFuel returned (64 - hit.checks)
  rw [show hit.checks + (64 - hit.checks) = 64 by omega] at more
  apply List.mem_filterMap.mpr
  refine ⟨⟨d, e.index, e.form.query, .returned hit⟩, List.mem_filterMap.mpr ⟨d, ?_, ?_⟩, rfl⟩
  · exact List.mem_range.mpr (by omega)
  · simp [reached, eligible, more]

inductive History where
  | n5592907 | n5589199
  deriving DecidableEq, Repr

def History.input : History → Nat
  | .n5592907 => 5592907
  | .n5589199 => 5589199

def startPoint (h : History) : Point :=
  let prevQ := match h with | .n5592907 => 4162 | .n5589199 => 3750
  ⟨⟨20, ⟨prevQ, 2357, 9⟩⟩, 1, ⟨[], []⟩⟩

def publicHandoff : View :=
  .forward ⟨0b1010101010, 2364, 137, 20, 1, (2357, 9), some 3, ⟨[], []⟩⟩

theorem commonHandoff (h : History) :
    (eligibleSquares h.input).head? = some ⟨20, (startPoint h).visit.form, 3⟩ ∧
    handoff? h.input = some (startPoint h) ∧
    observe h.input (.forward (startPoint h)) = publicHandoff ∧ h.input.log2 + 1 = 23 := by
  cases h <;> decide +kernel

def sendBit (h : History) : Bool := (initial h.input).q > (radicand h.input).sqrt

theorem privateRegisters (h : History) :
    (initial h.input).q = (match h with | .n5592907 => 4411 | .n5589199 => 703) ∧
    sendBit h = (h == .n5592907) ∧
    inverseRoot? h.input ⟨20, (startPoint h).visit.form, 3⟩ =
      some ⟨3, 2363, match h with | .n5592907 => 3046 | .n5589199 => 1810⟩ := by
  cases h <;> decide +kernel

theorem initializerRevealsBit (h : History) :
    (inverseRoot? h.input ⟨20, (startPoint h).visit.form, 3⟩).map
      (fun f => decide (f.q > (radicand h.input).sqrt)) = some (sendBit h) := by
  cases h <;> decide +kernel

/-- The promise is true on both histories before any choice is made. -/
theorem turningWorks (h : History) :
    let e : Square := ⟨20, (startPoint h).visit.form, 3⟩
    (match reverseSquare h.input e with
     | .returned hit => proper h.input hit.divisor
     | _ => false) = true := by
  cases h <;> decide +kernel

theorem elevenTickSquares (h : History) : candidates h.input (startPoint h) 11 = (match h with
    | .n5592907 => [
        ⟨0, 20, (2357, 9), .returned ⟨11, 2317, 2317, 662, 331⟩⟩,
        ⟨10, 30, (828, 2809), .returned ⟨13, 2317, 2317, 331, 331⟩⟩]
    | .n5589199 => [
        ⟨0, 20, (2357, 9), .returned ⟨12, 2233, 2233, 203, 203⟩⟩,
        ⟨2, 22, (343, 2025), .returned ⟨9, 2343, 2343, 22, 11⟩⟩,
        ⟨6, 26, (2243, 3721), .returned ⟨10, 2233, 2233, 4466, 2233⟩⟩]) := by
  cases h <;> decide +kernel

def winningTicks : History → List Tick
  | .n5592907 => List.replicate 11 .check
  | .n5589199 => [.advance, .advance] ++ List.replicate 9 .check

/-- Even a schedule tailored to the private input has only one possible
paid trace if it finishes by tick eleven. Saves and restores may interleave. -/
theorem forcedEleven (h : History) {choose : List View → Command} {steps : Nat}
    {s : Session} {e : Square} {hit : Symmetry} (played : play h.input choose steps = some s)
    (finish : s.walker.active = .finished e hit) (deadline : s.paid.length ≤ 11) :
    s.paid = winningTicks h := by
  have runAt : run h.input choose steps (.start h.input (startPoint h)) = some s := by
    simpa [play, (commonHandoff h).2.1] using played
  obtain ⟨d, q, reached, eligible, _, returned, sub⟩ := factorRoute runAt finish
  have clock : d + hit.checks ≤ s.paid.length := by simpa using sub.length_le
  have inWindow := workInWindow (horizon := 11) (by omega) (by omega) reached eligible returned
  rw [elevenTickSquares] at inWindow
  cases h with
  | n5592907 =>
    simp [Candidate.work?] at inWindow
    obtain ⟨rfl, count⟩ : d = 0 ∧ hit.checks = 11 := by omega
    rw [count] at sub
    exact (sub.eq_of_length_le (by simpa using deadline)).symm
  | n5589199 =>
    simp [Candidate.work?] at inWindow
    obtain ⟨rfl, count⟩ : d = 2 ∧ hit.checks = 9 := by omega
    rw [count] at sub
    exact (sub.eq_of_length_le (by simpa using deadline)).symm

def WinsBy {M : Type v} (budget : Nat) (send : History → M) (controller : Controller M) : Prop :=
  ∀ h, WinsOn h.input budget (controller (send h))

/-- At a forward arrival, turn at the first square for a set bit and at the
next square for a clear bit. Once in reverse, keep checking. -/
def registered (bit : Bool) : List View → Command
  | .forward f :: _ =>
    if f.root.isSome && (bit || 1 < f.ordinal) then .pay .check else .pay .advance
  | _ => .pay .check

def turnNow (_ : Unit) (_ : List View) : Command := .pay .check

theorem registeredReceipts (h : History) :
    receipt h.input (registered (sendBit h)) 11 = some (match h with
    | .n5592907 => ⟨20, 11, 331, 11, ⟨0, 0⟩⟩
    | .n5589199 => ⟨22, 9, 11, 11, ⟨0, 0⟩⟩) := by
  cases h <;> decide +kernel

theorem immediateReceipts (h : History) :
    let checks := match h with | .n5592907 => 11 | .n5589199 => 12
    receipt h.input (turnNow ()) checks = some
      ⟨20, checks, match h with | .n5592907 => 331 | .n5589199 => 203, checks, ⟨0, 0⟩⟩ := by
  cases h <;> decide +kernel

theorem passReceipts (h : History) :
    let ticks := match h with | .n5592907 => 23 | .n5589199 => 11
    receipt h.input (registered false) ticks = some (match h with
    | .n5592907 => ⟨30, 13, 331, 23, ⟨0, 0⟩⟩
    | .n5589199 => ⟨22, 9, 11, 11, ⟨0, 0⟩⟩) := by
  cases h <;> decide +kernel

theorem oneBitWins : WinsBy 11 sendBit registered := by
  intro h
  exact winsOfReceipt (registeredReceipts h) (by cases h <;> decide)

theorem noBitWins : WinsBy 12 (fun _ => ()) turnNow := by
  intro h
  exact winsOfReceipt (immediateReceipts h) (by cases h <;> decide)

/-- Any deterministic departure encoder winning at eleven ticks must
distinguish the two inputs, regardless of its message alphabet. -/
theorem deadlineSeparation {M : Type v} (send : History → M) (controller : Controller M)
    (wins : WinsBy 11 send controller) : send .n5592907 ≠ send .n5589199 := by
  intro same
  obtain ⟨i, x, e, a, left, endA, _, timeA⟩ := wins .n5592907
  obtain ⟨j, y, f, b, right, endB, _, timeB⟩ := wins .n5589199
  have firstA := forcedEleven _ left endA timeA
  have firstB := forcedEleven _ right endB timeB
  simp only [play, (commonHandoff _).2.1, same] at left right
  have impossible : Tick.check = .advance := commonFirstTick
    ((commonHandoff .n5592907).2.2.1.trans (commonHandoff .n5589199).2.2.1.symm)
    left right (by rw [firstA]; decide) (by rw [firstB]; decide)
  contradiction

theorem WinsBy.mono {M : Type v} {a b : Nat} {send : History → M} {controller : Controller M}
    (wins : WinsBy a send controller) (le : a ≤ b) : WinsBy b send controller := by
  intro h
  obtain ⟨steps, s, e, hit, ran, finished, factor, clock⟩ := wins h
  exact ⟨steps, s, e, hit, ran, finished, factor, Nat.le_trans clock le⟩

/-- Exact best worst-case arithmetic deadlines, for a Unit message and a Bool
message, with arbitrary deterministic controllers and free opaque checkpoints. -/
theorem priceOfDeadline (t : Nat) :
    ((∃ rule : Controller Unit, WinsBy t (fun _ => ()) rule) ↔ 12 ≤ t) ∧
    ((∃ (send : History → Bool) (rule : Controller Bool), WinsBy t send rule) ↔ 11 ≤ t) := by
  constructor
  · constructor
    · rintro ⟨rule, wins⟩
      apply Nat.le_of_not_lt
      intro tooSoon
      exact deadlineSeparation _ rule (wins.mono (by omega)) rfl
    · exact fun fits => ⟨turnNow, noBitWins.mono fits⟩
  · constructor
    · rintro ⟨send, rule, wins⟩
      apply Nat.le_of_not_lt
      intro tooSoon
      obtain ⟨i, s, e, hit, runAt, finish, _, bound⟩ := wins .n5592907
      have only := forcedEleven _ runAt finish (by omega)
      rw [only] at bound
      change 11 ≤ t at bound
      omega
    · exact fun fits => ⟨sendBit, registered, oneBitWins.mono fits⟩

end Return.Deadline
