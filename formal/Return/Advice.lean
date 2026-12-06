import Return.SerialBounds
import Return.ForwardInvariant

namespace Return.Serial

def PublicForm.canAdvance (a : PublicForm) : Bool :=
  a.index < 2 * a.cutoff + 2 && !a.root.any (· == 1)

theorem advanceAvailable (n : Nat) (p : Point) :
    (publicForm n p).canAdvance = (p.next? n).isSome := by
  cases test : p.visit.square? <;>
    simp [PublicForm.canAdvance, publicForm, Point.next?, test, guard] <;>
    split <;> simp_all [failure]

/-- A single transition exposes the two adjacent Q's and the new P. -/
def observedD (a b : PublicForm) : Nat := b.query.1 * b.query.1 + a.query.2 * b.query.2

def inputOfD (d : Nat) : Nat := if d % 2 = 0 then d / 2 else d

theorem inputOfRadicand {n : Nat} (odd : n % 2 = 1) : inputOfD (radicand n) = n := by
  unfold radicand
  split <;> simp [inputOfD, odd]

theorem consecutiveObservations {n : Nat} (odd : n % 2 = 1) {p q : Point}
    (visited : p.visit ∈ forward n) (step : p.next? n = some q) :
    observedD (publicForm n p) (publicForm n q) = radicand n ∧
    inputOfD (observedD (publicForm n p) (publicForm n q)) = n := by
  have inv := (consecutiveInvariant odd visited).2
  simp [Point.next?, guard] at step
  split at step <;> simp_all [failure]
  subst q
  exact ⟨inv, (congrArg inputOfD inv).trans (inputOfRadicand odd)⟩

/-- Recover the hidden preceding coefficient by exact division. The rest of
the saved forward point is public. -/
def restorePoint (n : Nat) (a : PublicForm) : Point :=
  let (p, q) := a.query
  ⟨⟨a.index, ⟨(radicand n - p * p) / q, p, q⟩⟩, a.ordinal, a.records⟩

theorem restorePoint_eq {n : Nat} (odd : n % 2 = 1) {p : Point} (visited : p.visit ∈ forward n) :
    restorePoint n (publicForm n p) = p := by
  have inv := forwardInvariant odd _ visited
  have pos := (consecutiveInvariant odd visited).1
  have gap : radicand n - p.visit.form.p * p.visit.form.p = p.visit.form.prevQ * p.visit.form.q := by
    unfold Form.Invariant at inv; omega
  simp [restorePoint, publicForm, Form.query, gap, Nat.mul_div_cancel _ pos]

/-- A finite winning prefix from this particular forward cursor. Only paid
operations count against the budget. -/
def WinsFrom (n : Nat) (p : Point) (budget : Nat) (choose : List View → Command) : Prop :=
  ∃ steps s e hit, run n choose steps (.start n p) = some s ∧ s.walker.active = .finished e hit ∧
    proper n hit.divisor = true ∧ s.paid.length ≤ budget

private theorem routeOfWin {n budget : Nat} {p : Point} {choose : List View → Command}
    (win : WinsFrom n p budget choose) :
    ∃ d c e hit, linear n (.forward p) (List.replicate d .advance ++ List.replicate c .check) =
      some (.finished e hit) ∧ proper n hit.divisor = true ∧ d + c ≤ budget := by
  obtain ⟨i, s, e, hit, ran, finish, proper, clock⟩ := win
  obtain ⟨word, sub, path⟩ := paidPath ran
  rw [finish] at path
  obtain ⟨d, _, _, _, rfl, _⟩ := linearFactor path
  exact ⟨d, hit.checks, e, hit, path, proper, by simpa using Nat.le_trans sub.length_le clock⟩

private def routes (budget : Nat) : List (List Tick) :=
  (List.range (budget + 1)).flatMap fun d =>
    (List.range (budget - d + 1)).map fun c => List.replicate d .advance ++ List.replicate c .check

private def succeeds (n : Nat) (p : Point) (word : List Tick) : Bool :=
  match linear n (.forward p) word with
  | some (.finished _ hit) => proper n hit.divisor
  | _ => false

/-- Controller computation is free. Enumerate the forward distances and
reverse lengths in the allowance, testing them with the real paid operations. -/
def selectRoute (n : Nat) (p : Point) (budget : Nat) : List Tick :=
  ((routes budget).find? (succeeds n p)).getD []

theorem selectRoute_spec {n budget : Nat} {p : Point} {choose : List View → Command}
    (win : WinsFrom n p budget choose) :
    ∃ e hit, linear n (.forward p) (selectRoute n p budget) = some (.finished e hit) ∧
      proper n hit.divisor = true ∧ (selectRoute n p budget).length ≤ budget := by
  obtain ⟨d, c, e, hit, path, proper, cost⟩ := routeOfWin win
  have member : List.replicate d .advance ++ List.replicate c .check ∈ routes budget :=
    List.mem_flatMap.mpr ⟨d, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩⟩
  cases found : (routes budget).find? (succeeds n p) with
  | none => exact False.elim ((List.find?_eq_none.mp found _ member) (by simp [succeeds, path, proper]))
  | some word =>
    have succeedsHere := List.find?_some found
    obtain ⟨a, ha, inRow⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
    obtain ⟨b, hb, form⟩ := List.mem_map.mp inRow
    have size : word.length ≤ budget := by
      have := List.mem_range.mp ha
      have := List.mem_range.mp hb
      rw [← form, List.length_append, List.length_replicate, List.length_replicate]
      omega
    simp only [selectRoute, found, Option.getD_some]
    unfold succeeds at succeedsHere
    split at succeedsHere
    next e hit eq => exact ⟨e, hit, eq, succeedsHere, size⟩
    next => contradiction

theorem followTicks {n : Nat} {choose : List View → Command} {s : Session}
    {word : List Tick} {c : Cursor} (path : linear n s.walker.active word = some c)
    (policy : ∀ (later : List View) t, word[later.length]? = some t →
      choose (later ++ s.views) = .pay t) :
    ∃ last, run n choose word.length s = some last ∧ last.walker.active = c ∧
      last.paid = s.paid ++ word := by
  induction word generalizing s with
  | nil =>
    simp [linear] at path
    exact ⟨s, rfl, path, by simp⟩
  | cons t ts ih =>
    obtain ⟨next, stepped, tail⟩ := Option.bind_eq_some_iff.mp path
    let w := {s.walker with active := next}
    let after := s.record n (.pay t) w
    have cmd : choose s.views = .pay t := policy [] t rfl
    have acted : s.walker.act n (.pay t) = some w := by simp [Walker.act, stepped, w]
    have further (later : List View) u (atTick : ts[later.length]? = some u) :
        choose (later ++ after.views) = .pay u := by
      have fromStart := policy (later ++ [observe n next]) u (by simpa using atTick)
      simpa [after, w, Session.record, List.append_assoc] using fromStart
    obtain ⟨last, ran, arrived, paid⟩ := ih (s := after) tail further
    exact ⟨last, by simpa [run, cmd, acted, after] using ran, arrived,
      by simpa [after, Session.record, Command.tick?, List.append_assoc] using paid⟩

/-- Read the public history in chronological order. At the first square
save, probe one forward form, restore slot zero, and execute the selected
route. Without an available probe, keep checking the current reversal. -/
def withoutAdvice (budget : Nat → Nat) (_ : Unit) (history : List View) : Command :=
  match history.reverse with
  | .forward first :: rest =>
    if first.canAdvance then
      match rest with
      | [] => .save
      | [_] => .pay .advance
      | [_, .forward _] => .restore 0
      | _ :: .forward second :: _ :: later =>
        let n := inputOfD (observedD first second)
        let word := selectRoute n (restorePoint n first) (budget n)
        .pay (word[later.length]?.getD .check)
      | _ => .pay .check
    else .pay .check
  | _ => .pay .check

private theorem atBoundary {n budget : Nat} {p : Point} {choose : List View → Command}
    (win : WinsFrom n p budget choose) (blocked : p.next? n = none) :
    ∃ c e hit, linear n (.forward p) (List.replicate c .check) = some (.finished e hit) ∧
      proper n hit.divisor = true ∧ c ≤ budget := by
  obtain ⟨d, c, e, hit, path, proper, cost⟩ := routeOfWin win
  cases d with
  | zero => exact ⟨c, e, hit, path, proper, by omega⟩
  | succ d => simp [List.replicate_succ, linear, pay, blocked] at path

/-- One zero-advice controller works on all reachable forward points of all
odd inputs. A budget can depend on the input and is consulted only after
the observations recover that input. -/
theorem oneExtraTickFrom (budget : Nat → Nat) {n : Nat} (odd : n % 2 = 1) {p : Point}
    (visited : p.visit ∈ forward n) {informed : List View → Command}
    (win : WinsFrom n p (budget n) informed) :
    WinsFrom n p (budget n + 1) (withoutAdvice budget ()) := by
  let start := Session.start n p
  let first := publicForm n p
  cases moved : p.next? n with
  | none =>
    have closed : first.canAdvance = false := by simp [first, advanceAvailable, moved]
    obtain ⟨c, e, hit, path, proper, bound⟩ := atBoundary win moved
    obtain ⟨last, ran, finished, paid⟩ := followTicks (s := start) (choose := withoutAdvice budget ())
      path (by
        intro later t atTick
        have eq := List.mem_replicate.mp (List.mem_of_getElem? atTick)
        change withoutAdvice budget () (later ++ [.forward first]) = _
        simp [withoutAdvice, closed, eq.2])
    exact ⟨_, last, e, hit, ran, finished, proper, by simp [paid, start, Session.start]; omega⟩
  | some q =>
    have available : first.canAdvance = true := by simp [first, advanceAvailable, moved]
    let second := publicForm n q
    let saved := start.record n .save ⟨.forward p, [.forward p], 0⟩
    let advanced := saved.record n (.pay .advance) ⟨.forward q, [.forward p], 0⟩
    let restored := advanced.record n (.restore 0) ⟨.forward p, [.forward p], 1⟩
    have known : inputOfD (observedD first second) = n := (consecutiveObservations odd visited moved).2
    have point : restorePoint n first = p := restorePoint_eq odd visited
    let word := selectRoute n p (budget n)
    obtain ⟨e, hit, path, proper, bound⟩ := selectRoute_spec win
    have resume (later : List View) t (atTick : word[later.length]? = some t) :
        withoutAdvice budget () (later ++ restored.views) = .pay t := by
      change withoutAdvice budget () (later ++ [.forward first, .forward second, .forward first, .forward first]) = _
      simp [withoutAdvice, available, known, point, ← show word = selectRoute n p (budget n) from rfl, atTick]
    obtain ⟨last, ran, finished, paid⟩ := followTicks (s := restored) path resume
    refine ⟨word.length + 3, last, e, hit, ?_, finished, proper, ?_⟩
    · have saveCmd : withoutAdvice budget () start.views = .save := by
        change withoutAdvice budget () [.forward first] = _; simp [withoutAdvice, available]
      have moveCmd : withoutAdvice budget () saved.views = .pay .advance := by
        change withoutAdvice budget () [.forward first, .forward first] = _; simp [withoutAdvice, available]
      have restoreCmd : withoutAdvice budget () advanced.views = .restore 0 := by
        change withoutAdvice budget () [.forward second, .forward first, .forward first] = _
        simp [withoutAdvice, available]
      change run n _ (word.length + 3) start = _
      rw [run, saveCmd]
      change run n _ (word.length + 2) saved = _
      have moveStep : saved.walker.act n (.pay .advance) = some ⟨.forward q, [.forward p], 0⟩ := by
        simp [saved, start, Session.start, Session.record, Walker.act, pay, moved]
      rw [run, moveCmd, moveStep]
      change run n _ (word.length + 1) advanced = _
      rw [run, restoreCmd]
      exact ran
    · change last.paid.length ≤ _
      rw [paid]
      change ([Tick.advance] ++ word).length ≤ _
      simp [word] at bound ⊢
      omega

theorem handoffVisit {n : Nat} {p : Point} (handoff : handoff? n = some p) : p.visit ∈ forward n := by
  cases snaps : snapshots n with
  | nil => simp [handoff?, exactPrefix, snaps, exactPrefix.throughStop] at handoff
  | cons s tail =>
    simp [handoff?, exactPrefix, snaps, exactPrefix.throughStop] at handoff
    subst p
    obtain ⟨⟨v, visited, test⟩, _⟩ := snapshotSources (show s ∈ snapshots n by simp [snaps])
    have vi : v = ⟨s.square.index, s.square.form⟩ := by
      simp [Visit.square?, guard] at test
      split at test <;> simp_all [failure]
      split at test <;> simp_all
      rw [← test]
    exact vi ▸ visited

/-- For any advice alphabet, sender and adaptive controller, this single
zero-message rule pays at most one extra tick on every winning odd input. -/
theorem oneExtraTick {M : Type u} (budget : Nat → Nat) (send : Nat → M) (controller : Controller M)
    {n : Nat} (odd : n % 2 = 1) (win : WinsOn n (budget n) (controller (send n))) :
    WinsOn n (budget n + 1) (withoutAdvice budget ()) := by
  cases handoff : handoff? n with
  | none => simp [WinsOn, play, handoff] at win
  | some p =>
    have informed : WinsFrom n p (budget n) (controller (send n)) := by
      simpa [WinsFrom, WinsOn, play, handoff] using win
    simpa [WinsFrom, WinsOn, play, handoff] using oneExtraTickFrom budget odd (handoffVisit handoff) informed

/-- Fix only the announced deadline. The same zero-bit controller covers
every odd input for which even a privately chosen schedule can succeed. -/
theorem adviceCeiling (time : Nat) :
    ∃ rule : Controller Unit, ∀ n, n % 2 = 1 →
      (∃ informed : List View → Command, WinsOn n time informed) → WinsOn n (time+1) (rule ()) := by
  refine ⟨withoutAdvice (fun _ => time), fun n odd ⟨informed, win⟩ => ?_⟩
  exact oneExtraTick (fun _ => time) (fun _ => ()) (fun _ => informed) odd win

end Return.Serial
