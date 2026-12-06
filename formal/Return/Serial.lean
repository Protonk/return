import Return.Resume

namespace Return.Serial

/-- On an ineligible form, ordinal is the ordinal of the next square. -/
structure Point where
  visit : Visit
  ordinal : Nat
  records : Records
  deriving Repr, DecidableEq

def handoff? (n : Nat) : Option Point :=
  (exactPrefix n).head?.map fun snap =>
    ⟨⟨snap.square.index, snap.square.form⟩, snap.ordinal, snap.records⟩

/-- Passing a square is the controller's choice. Apply the ordinary record
update on departure and respect the period and the forward bound. -/
def Point.next? (n : Nat) (f : Point) : Option Point := do
  let d := radicand n
  let limit := cutoff d
  let test := f.visit.square?
  guard (f.visit.index < 2 * limit + 2 && !test.any (·.root == 1))
  let after := match test with
    | some e => { f.records with queue := consume f.records.queue e.lookupPair }
    | none => f.records
  return ⟨⟨f.visit.index + 1, advance d.sqrt f.visit.form⟩,
    f.ordinal + test.toList.length, after.depart limit .literal f.visit.form⟩

inductive Tick where
  | advance | check
  deriving Repr, DecidableEq

inductive Cursor where
  | forward (point : Point)
  | back (source : Square) (checks : Nat) (current : Form)
  | finished (source : Square) (hit : Symmetry)
  | invalid
  deriving Repr, DecidableEq

private def check (n : Nat) (source : Square) (done : Nat) (f : Form) : Cursor :=
  match reverseStep n (radicand n) (radicand n).sqrt f with
  | .more next => .back source (done + 1) next
  | .symmetry p nextP q d => .finished source ⟨done + 1, p, nextP, q, d⟩
  | .invalid => .invalid

/-- Entering reverse and performing check one are one paid operation. -/
def pay (n : Nat) : Cursor → Tick → Option Cursor
  | .forward p, .advance => (p.next? n).map .forward
  | .forward p, .check => do
    let e ← p.visit.square?
    return match inverseRoot? n e with
      | none => .invalid
      | some init => check n e 0 init
  | .back e done f, .check => some (check n e done f)
  | _, _ => none

structure PublicForm where
  leadingTen : Nat
  sqrt : Nat
  cutoff : Nat
  index : Nat
  ordinal : Nat
  query : Query
  root : Option Nat
  records : Records
  deriving Repr, DecidableEq

inductive View where
  | forward (form : PublicForm)
  | back (index checks : Nat) (current : Form)
  | finished (index : Nat) (hit : Symmetry)
  | invalid
  deriving Repr, DecidableEq

def publicForm (n : Nat) (p : Point) : PublicForm :=
  let d := radicand n
  ⟨n >>> (n.log2 + 1 - 10), d.sqrt, cutoff d, p.visit.index, p.ordinal,
    p.visit.form.query, p.visit.square?.map (·.root), p.records⟩

def observe (n : Nat) : Cursor → View
  | .forward p => .forward (publicForm n p)
  | .back e checks f => .back e.index checks f
  | .finished e hit => .finished e.index hit
  | .invalid => .invalid

inductive Command where
  | pay (tick : Tick)
  | save
  | restore (slot : Nat)
  deriving Repr, DecidableEq

def Command.tick? : Command → Option Tick
  | .pay t => some t
  | _ => none

structure Walker where
  active : Cursor
  bank : List Cursor
  restores : Nat
  deriving Repr, DecidableEq

/-- Save any active cursor. Slot zero is the latest save. Restores preserve
the bank, including saved partial reversals. Only the active cursor can step. -/
def Walker.act (n : Nat) (w : Walker) : Command → Option Walker
  | .pay t => (pay n w.active t).map fun c => {w with active := c}
  | .save => some {w with bank := w.active :: w.bank}
  | .restore i => w.bank[i]?.map fun c => {w with active := c, restores := w.restores + 1}

structure Session where
  walker : Walker
  paid : List Tick
  views : List View
  deriving Repr, DecidableEq

def Session.start (n : Nat) (p : Point) : Session :=
  ⟨⟨.forward p, [], 0⟩, [], [observe n (.forward p)]⟩

def Session.record (n : Nat) (s : Session) (cmd : Command) (w : Walker) : Session :=
  ⟨w, s.paid ++ cmd.tick?.toList, observe n w.active :: s.views⟩

/-- All controllers receive the public transcript, newest observation first.
They can remember every observation and all their own deterministic choices. -/
abbrev Controller (M : Type u) := M → List View → Command

def run (n : Nat) (choose : List View → Command) : Nat → Session → Option Session
  | 0, s => some s
  | steps + 1, s => do
    let cmd := choose s.views
    let w ← s.walker.act n cmd
    run n choose steps (s.record n cmd w)

def play (n : Nat) (choose : List View → Command) (steps : Nat) : Option Session := do
  let p ← handoff? n
  run n choose steps (.start n p)

/-- A successful finite prefix may contain any number of free operations. -/
def WinsOn (n budget : Nat) (choose : List View → Command) : Prop :=
  ∃ steps s e hit, play n choose steps = some s ∧ s.walker.active = .finished e hit ∧
    proper n hit.divisor = true ∧ s.paid.length ≤ budget

def Session.checkpoints (s : Session) : Resume.Checkpoints := ⟨s.walker.bank.length, s.walker.restores⟩

def Session.price (s : Session) (save restore : Nat) : Nat :=
  s.paid.length + s.checkpoints.saves * save + s.checkpoints.restores * restore

structure Receipt where
  index : Nat
  checks : Nat
  divisor : Nat
  ticks : Nat
  checkpoints : Resume.Checkpoints
  deriving Repr, DecidableEq

def receipt (n : Nat) (choose : List View → Command) (steps : Nat) : Option Receipt := do
  let s ← play n choose steps
  let .finished e hit := s.walker.active | none
  guard (proper n hit.divisor)
  return ⟨e.index, hit.checks, hit.divisor, s.paid.length, s.checkpoints⟩

private theorem receiptSpec {n steps : Nat} {choose : List View → Command} {r : Receipt}
    (result : receipt n choose steps = some r) :
    ∃ s e hit, play n choose steps = some s ∧ s.walker.active = .finished e hit ∧
      proper n hit.divisor = true ∧ r = ⟨e.index, hit.checks, hit.divisor, s.paid.length, s.checkpoints⟩ := by
  cases done : play n choose steps with
  | none => simp [receipt, done] at result
  | some s =>
    cases active : s.walker.active <;> simp [receipt, done, active, guard] at result
    rename_i e hit
    split at result <;> simp [failure] at result
    subst r
    exact ⟨s, e, hit, rfl, active, by assumption, rfl⟩

theorem winsOfReceipt {n steps budget : Nat} {choose : List View → Command} {r : Receipt}
    (result : receipt n choose steps = some r) (time : r.ticks ≤ budget) : WinsOn n budget choose := by
  obtain ⟨s, e, hit, ran, finish, factor, rfl⟩ := receiptSpec result
  exact ⟨steps, s, e, hit, ran, finish, factor, time⟩

theorem priceOfReceipt {n steps : Nat} {choose : List View → Command} {r : Receipt}
    (result : receipt n choose steps = some r) (save restore : Nat) :
    (play n choose steps).map (·.price save restore) =
      some (r.ticks + r.checkpoints.saves * save + r.checkpoints.restores * restore) := by
  obtain ⟨s, e, hit, ran, _, _, rfl⟩ := receiptSpec result
  rw [ran]; rfl

/-- A linear run uses the same individual arithmetic ticks as the controller. -/
def linear (n : Nat) : Cursor → List Tick → Option Cursor
  | c, [] => some c
  | c, t :: rest => (pay n c t).bind (linear n · rest)

def forwardAt (n : Nat) : Nat → Point → Option Point
  | 0, p => some p
  | d + 1, p => (p.next? n).bind (forwardAt n d)

theorem forwardAt_index {n d : Nat} {p q : Point} (path : forwardAt n d p = some q) :
    q.visit.index = p.visit.index + d := by
  induction d generalizing p with
  | zero => simp [forwardAt] at path; simp [path]
  | succ d ih =>
    obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp path
    have idx := ih rest
    simp [Point.next?, guard] at step
    split at step
    · simp at step
      subst mid
      dsimp at idx
      omega
    · simp [failure] at step

private theorem finishedLinear {n : Nat} {src e : Square} {a hit : Symmetry} {word : List Tick}
    (ends : linear n (.finished src a) word = some (.finished e hit)) :
    word = [] ∧ src = e ∧ a = hit := by
  cases word with
  | nil => simpa [linear] using ends
  | cons t ts => cases t <;> simp [linear, pay] at ends

private theorem invalidLinear {n : Nat} {e : Square} {hit : Symmetry} {word : List Tick}
    (ends : linear n .invalid word = some (.finished e hit)) : False := by
  cases word with
  | nil => simp [linear] at ends
  | cons t ts => cases t <;> simp [linear, pay] at ends

private theorem backPath {n : Nat} {origin e : Square} {done : Nat} {f : Form}
    {word : List Tick} {hit : Symmetry} (ends : linear n (.back origin done f) word = some (.finished e hit)) :
    origin = e ∧ word = List.replicate word.length .check ∧ hit.checks = done + word.length ∧
    reverseChecks n (radicand n) (radicand n).sqrt word.length done f = .returned hit := by
  induction word generalizing done f with
  | nil => simp [linear] at ends
  | cons t ts ih =>
    cases t with
    | advance => simp [linear, pay] at ends
    | check =>
      simp only [linear, pay, Option.bind_some] at ends
      cases one : reverseStep n (radicand n) (radicand n).sqrt f with
      | more next =>
        obtain ⟨source, tail, count, result⟩ := ih (by simpa [Serial.check, one] using ends)
        refine ⟨source, by simpa [List.replicate_succ] using congrArg (Tick.check :: ·) tail,
          by simp; omega, ?_⟩
        simpa [reverseChecks, one] using result
      | symmetry p nextP q div =>
        obtain ⟨rfl, source, rfl⟩ := finishedLinear (by simpa [Serial.check, one] using ends)
        exact ⟨source, rfl, rfl, by simp [reverseChecks, one]⟩
      | invalid => exact False.elim (invalidLinear (by simpa [Serial.check, one] using ends))

/-- Every successful linear path advances to its source square, then pays
exactly the equality checks of its completed reversal. -/
theorem linearFactor {n : Nat} {p : Point} {word : List Tick} {e : Square} {hit : Symmetry}
    (ends : linear n (.forward p) word = some (.finished e hit)) :
    ∃ d q, forwardAt n d p = some q ∧ q.visit.square? = some e ∧
      word = List.replicate d .advance ++ List.replicate hit.checks .check ∧
      reverseSquare n e hit.checks = .returned hit := by
  induction word generalizing p with
  | nil => simp [linear] at ends
  | cons t ts ih =>
    cases t with
    | advance =>
      cases step : p.next? n with
      | none => simp [linear, pay, step] at ends
      | some mid =>
        obtain ⟨d, q, reached, square, path, hitEq⟩ := ih (by simpa [linear, pay, step] using ends)
        exact ⟨d + 1, q, by simp [forwardAt, step, reached], square,
          by simp [List.replicate_succ, path], hitEq⟩
    | check =>
      cases test : p.visit.square? with
      | none => simp [linear, pay, test] at ends
      | some src =>
        cases init : inverseRoot? n src with
        | none => exact False.elim (invalidLinear (by simpa [linear, pay, test, init] using ends))
        | some f =>
          have back : linear n (.back src 0 f) (.check :: ts) = some (.finished e hit) := by
            simpa [linear, pay, test, init] using ends
          obtain ⟨rfl, word, count, reversal⟩ := backPath back
          simp only [Nat.zero_add] at count
          exact ⟨0, p, rfl, test, by simpa [count] using word, by simpa [reverseSquare, init, count] using reversal⟩

private theorem executeChecks {n fuel done : Nat} {e : Square} {f : Form} {hit : Symmetry}
    (result : reverseChecks n (radicand n) (radicand n).sqrt fuel done f = .returned hit) :
    ∃ ticks, hit.checks = done + ticks ∧ linear n (.back e done f) (List.replicate ticks .check) =
      some (.finished e hit) := by
  induction fuel generalizing done f with
  | zero => contradiction
  | succ k ih =>
    rw [reverseChecks] at result
    cases one : reverseStep n (radicand n) (radicand n).sqrt f with
    | invalid => simp [one] at result
    | more next =>
      obtain ⟨c, count, path⟩ := ih (by simpa [one] using result)
      exact ⟨c+1, by omega, by simpa [List.replicate_succ, linear, pay, Serial.check, one] using path⟩
    | symmetry p pp q divisor =>
      simp [one] at result
      subst hit
      exact ⟨1, rfl, by simp [List.replicate_succ, linear, pay, Serial.check, one]⟩

/-- A completed ordinary reversal runs on the serial walker in exactly its
reported number of checks, including its first and last comparisons. -/
theorem payReversal {n fuel : Nat} {p : Point} {e : Square} {hit : Symmetry}
    (square : p.visit.square? = some e) (result : reverseSquare n e fuel = .returned hit) :
    linear n (.forward p) (List.replicate hit.checks .check) = some (.finished e hit) := by
  cases init : inverseRoot? n e with
  | none => simp [reverseSquare, init] at result
  | some f =>
    obtain ⟨c, hc, path⟩ := executeChecks (e := e) (by simpa [reverseSquare, init] using result)
    simp only [Nat.zero_add] at hc
    rw [hc]
    cases c with
    | zero => simp [linear] at path
    | succ k => simpa [List.replicate_succ, linear, pay, square, init] using path

end Return.Serial
