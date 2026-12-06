import Return.DeadlineReach
import Return.Deadline
import Return.Advice

namespace Return.DeadlineFamily
open Serial

def attemptAt (h : Side) (d : Nat) : Option Attempt :=
  match h, d with
  | .first, 0 => some .first20
  | .second, 0 => some .second20
  | .second, 2 => some .second22
  | _, _ => none

theorem window (j : Nat) (h : Side) {d : Nat} (time : d ≤ 11) :
    ∃ q, forwardAt (input j h) d (start j h) = some q ∧
      q.visit.square? = (attemptAt h d).map (source j) := by
  obtain ⟨q, path, dest⟩ := advanceSegment j h d (p := start j h) (i := 20) rfl (by decide) (by omega)
  refine ⟨q, path, ?_⟩
  rw [dest, eligible j h (by omega) (by omega)]
  cases h <;> cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d => cases d <;> simp [attemptAt, rootPoly, source, square, Attempt.index, Attempt.side] <;> omega

def candidate (j d : Nat) (a : Attempt) : Deadline.Candidate :=
  ⟨d, a.index, (source j a).form.query, .returned (hit j a)⟩

private theorem attemptSide {h : Side} {d : Nat} {a : Attempt} (found : attemptAt h d = some a) :
    a.side = h := by
  unfold attemptAt at found
  split at found <;> simp_all <;> subst a <;> rfl

private theorem filterMap_congr {xs : List α} {f g : α → Option β}
    (atEach : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, atEach x List.mem_cons_self, ih (fun y hy => atEach y (.tail _ hy))]

/-- Every eligible source through F₃₁, with the actual completed symmetry
and proper divisor supplied by threeReturns. -/
theorem threeRows (j : Nat) (h : Side) :
    Deadline.candidates (input j h) (start j h) 11 = (match h with
    | .first => [candidate j 0 .first20]
    | .second => [candidate j 0 .second20, candidate j 2 .second22]) := by
  unfold Deadline.candidates
  refine Eq.trans (b := (List.range 12).filterMap fun d => (attemptAt h d).map (candidate j d)) ?_ ?_
  · apply filterMap_congr
    intro d mem
    obtain ⟨q, path, eligible⟩ := window j h (d := d) (by have := List.mem_range.mp mem; omega)
    cases found : attemptAt h d with
    | none => simp [path, eligible, found]
    | some a =>
      have ret := reverseSquare_moreFuel (threeReturns j a).1 (64 - checks a)
      rw [show checks a + (64 - checks a) = 64 by cases a <;> decide] at ret
      rw [attemptSide found] at ret
      simp [path, eligible, found, ret, candidate]
      rfl
  · cases h <;> rfl

def winningTicks : Side → List Tick
  | .first => List.replicate 11 .check
  | .second => [.advance, .advance] ++ List.replicate 9 .check

theorem forcedEleven (j : Nat) (h : Side) {choose : List View → Command} {i : Nat}
    {session : Session} {e : Square} {result : Symmetry} (ran : play (input j h) choose i = some session)
    (finish : session.walker.active = .finished e result) (clock : session.paid.length ≤ 11) :
    session.paid = winningTicks h := by
  simp only [play, ordinaryHandoff] at ran
  obtain ⟨d, q, there, test, _, returned, sub⟩ := factorRoute ran finish
  have work : d + result.checks ≤ session.paid.length := by simpa using sub.length_le
  have rows := Deadline.workInWindow (horizon := 11) (by omega) (by omega) there test returned
  rw [threeRows] at rows
  cases h with
  | first =>
    simp [candidate, Deadline.Candidate.work?, hit, checks] at rows
    obtain ⟨rfl, count⟩ := rows
    rw [count] at sub
    exact (sub.eq_of_length_le (by simpa using clock)).symm
  | second =>
    simp [candidate, Deadline.Candidate.work?, hit, checks] at rows
    obtain ⟨rfl, count⟩ : d = 2 ∧ result.checks = 9 := by omega
    rw [count] at sub
    exact (sub.eq_of_length_le (by simpa using clock)).symm

def best : Side → Attempt
  | .first => .first20
  | .second => .second22

private theorem linearAdvances {n d : Nat} {p q : Point} (walk : forwardAt n d p = some q) (word : List Tick) :
    linear n (.forward p) (List.replicate d .advance ++ word) = linear n (.forward q) word := by
  induction d generalizing p with
  | zero => simp [forwardAt] at walk; simp [walk]
  | succ d ih =>
    obtain ⟨next, step, rest⟩ := Option.bind_eq_some_iff.mp walk
    simpa [List.replicate_succ, linear, pay, step] using ih rest

theorem winningPath (j : Nat) (h : Side) :
    linear (input j h) (.forward (start j h)) (winningTicks h) =
      some (.finished (source j (best h)) (hit j (best h))) := by
  cases h with
  | first =>
    obtain ⟨p, here, test⟩ := window j .first (d := 0) (by decide)
    simp [forwardAt] at here
    subst p
    exact payReversal (p := start j .first) (e := source j .first20) (hit := hit j .first20)
      (fuel := checks .first20) test (threeReturns j .first20).1
  | second =>
    obtain ⟨q, path, test⟩ := window j .second (d := 2) (by decide)
    rw [show winningTicks .second = List.replicate 2 .advance ++ List.replicate 9 .check by rfl, linearAdvances path]
    exact payReversal (p := q) (e := source j .second22) (hit := hit j .second22)
      (fuel := checks .second22) test (threeReturns j .second22).1

def departure (j : Nat) (h : Side) : Bool :=
  decide ((initial (input j h)).q > (radicand (input j h)).sqrt)

/-- With a clear opening bit pass twice, then reverse. -/
def registered (bit : Bool) (views : List View) : Command :=
  if !bit && views.length ≤ 2 then .pay .advance else .pay .check

theorem registeredWins (j : Nat) (h : Side) : WinsOn (input j h) 11 (registered (departure j h)) := by
  have factor := (threeReturns j (best h)).2
  have side : (best h).side = h := by cases h <;> rfl
  rw [side] at factor
  obtain ⟨last, ran, finished, paid⟩ := followTicks (s := .start (input j h) (start j h))
    (choose := registered (departure j h)) (winningPath j h) (by
      intro later t tick
      simp only [departure, sendBit]
      cases h with
      | first =>
        have eq := (List.mem_replicate.mp (List.mem_of_getElem? tick)).2
        simp [registered, eq]
      | second =>
        cases len : later.length with
        | zero => simp [winningTicks, len] at tick; simp [registered, Session.start, len, tick]
        | succ l => cases l with
          | zero => simp [winningTicks, len] at tick; simp [registered, Session.start, len, tick]
          | succ k =>
            simp [winningTicks, len] at tick
            have eq := (List.mem_replicate.mp (List.mem_of_getElem?
              (show (List.replicate 9 Tick.check)[k]? = some t from tick))).2
            simp [registered, Session.start, len, eq])
  exact ⟨_, last, _, _, by simpa [play, ordinaryHandoff] using ran, finished, factor,
    by rw [paid]; change (winningTicks h).length ≤ 11; cases h <;> decide⟩

theorem publicAt (j : Nat) (h : Side) :
    observe (input j h) (.forward (start j h)) = .forward
      ⟨input j h >>> ((input j h).log2 + 1 - 10), s j, (8*s j+1).sqrt, 20, 1,
        (s j - 7, 9), some 3, ⟨[], []⟩⟩ := by
  simp only [observe, publicForm, start, commonCutoff]
  simp only [radicand_eq, inputSqrt, atTwenty, eligible j _ (by decide : 1 ≤ 20) (by decide : 20 ≤ 31)]
  rfl

theorem samePublic (j : Nat) (ten : ∀ h, input j h >>> ((input j h).log2 + 1 - 10) =
      input j .first >>> ((input j .first).log2 + 1 - 10)) :
    observe (input j .first) (.forward (start j .first)) =
    observe (input j .second) (.forward (start j .second)) := by
  rw [publicAt, publicAt, ten .second]

theorem separation {M : Type v} (j : Nat) (send : Side → M) (controller : Controller M)
    (same : observe (input j .first) (.forward (start j .first)) =
      observe (input j .second) (.forward (start j .second)))
    (wins : ∀ h, WinsOn (input j h) 11 (controller (send h))) : send .first ≠ send .second := by
  intro merge
  obtain ⟨i, x, e, a, ranA, finA, _, timeA⟩ := wins .first
  obtain ⟨k, y, f, b, ranB, finB, _, timeB⟩ := wins .second
  have firstA := forcedEleven _ _ ranA finA timeA
  have firstB := forcedEleven _ _ ranB finB timeB
  simp only [play, ordinaryHandoff, merge] at ranA ranB
  have conflict : Tick.check = .advance := commonFirstTick same ranA ranB
    (by rw [firstA]; decide) (by rw [firstB]; decide)
  contradiction

end Return.DeadlineFamily
