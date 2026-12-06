import Return.Serial

namespace Return.Serial

private def HasPath (n : Nat) (start : Point) (tape : List Tick) (c : Cursor) : Prop :=
  ∃ word, word.Sublist tape ∧ linear n (.forward start) word = some c

private structure Covered (n : Nat) (start : Point) (tape : List Tick) (w : Walker) : Prop where
  active : HasPath n start tape w.active
  saved : ∀ c ∈ w.bank, HasPath n start tape c

private theorem linear_snoc {n : Nat} {a b c : Cursor} {word : List Tick} {t : Tick}
    (path : linear n a word = some b) (step : pay n b t = some c) :
    linear n a (word ++ [t]) = some c := by
  induction word generalizing a with
  | nil => simp [linear] at path; simp [linear, path, step]
  | cons x xs ih =>
    obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp path
    simpa [linear, first] using ih rest

/-- Each saved cursor has its own linear ancestry in the paid operations.
Copying a cursor can copy its progress, but cannot concatenate two paths. -/
private theorem coveredAct {n : Nat} {p : Point} {tape : List Tick} {w next : Walker} {cmd : Command}
    (before : Covered n p tape w) (step : w.act n cmd = some next) :
    Covered n p (tape ++ cmd.tick?.toList) next := by
  cases cmd with
  | pay t =>
    cases paid : pay n w.active t with
    | none => simp [Walker.act, paid] at step
    | some c =>
      simp [Walker.act, paid] at step
      subst next
      obtain ⟨word, sub, path⟩ := before.active
      refine ⟨⟨word ++ [t], sub.append_right [t], linear_snoc path paid⟩, ?_⟩
      intro old mem
      obtain ⟨xs, sub, path⟩ := before.saved old mem
      exact ⟨xs, List.sublist_append_of_sublist_left sub, path⟩
  | save =>
    simp [Walker.act] at step
    subst next
    simp only [Command.tick?, Option.toList_none, List.append_nil]
    refine ⟨before.active, fun c mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | old
    · exact before.active
    · exact before.saved c old
  | restore i =>
    cases slot : w.bank[i]? with
    | none => simp [Walker.act, slot] at step
    | some c =>
      simp [Walker.act, slot] at step
      subst next
      simpa [Command.tick?] using
        (show Covered n p tape {w with active := c, restores := w.restores + 1} from
          ⟨before.saved c (List.mem_of_getElem? slot), before.saved⟩)

private theorem coveredRun {n : Nat} {p : Point} {choose : List View → Command}
    {steps : Nat} {s last : Session} (before : Covered n p s.paid s.walker)
    (reached : run n choose steps s = some last) : Covered n p last.paid last.walker := by
  induction steps generalizing s with
  | zero => simp [run] at reached; exact reached ▸ before
  | succ k ih =>
    obtain ⟨w, acted, rest⟩ := Option.bind_eq_some_iff.mp reached
    exact ih (s := s.record n (choose s.views) w) (coveredAct before acted) rest

private theorem squareIndex {v : Visit} {e : Square} (tested : v.square? = some e) :
    e.index = v.index := by
  simp [Visit.square?, guard] at tested
  split at tested <;> simp [failure] at tested
  split at tested <;> simp at tested
  subst e; rfl

theorem paidPath {n steps : Nat} {choose : List View → Command} {p : Point} {s : Session}
    (ran : run n choose steps (.start n p) = some s) :
    ∃ word, word.Sublist s.paid ∧ linear n (.forward p) word = some s.walker.active := by
  have initial : Covered n p [] (Session.start n p).walker :=
    ⟨⟨[], List.Sublist.refl _, rfl⟩, by simp [Session.start]⟩
  exact (coveredRun initial ran).active

/-- For every adaptive schedule with any finite number of opaque saves and
restores, the advances to the final source and all its checks occur in order
as a sublist of the actual paid ticks. -/
theorem factorRoute {n steps : Nat} {choose : List View → Command} {p : Point} {s : Session}
    {e : Square} {hit : Symmetry} (reached : run n choose steps (.start n p) = some s)
    (finished : s.walker.active = .finished e hit) :
    ∃ d q, forwardAt n d p = some q ∧ q.visit.square? = some e ∧ e.index = p.visit.index + d ∧
      reverseSquare n e hit.checks = .returned hit ∧
      (List.replicate d Tick.advance ++ List.replicate hit.checks Tick.check).Sublist s.paid := by
  obtain ⟨word, sub, path⟩ := paidPath reached
  rw [finished] at path
  obtain ⟨d, q, there, square, wordEq, returned⟩ := linearFactor path
  exact ⟨d, q, there, square, (squareIndex square).trans (forwardAt_index there),
    returned, wordEq ▸ sub⟩

theorem factorCost {n steps : Nat} {choose : List View → Command} {p : Point} {s : Session}
    {e : Square} {hit : Symmetry} (reached : run n choose steps (.start n p) = some s)
    (finished : s.walker.active = .finished e hit) :
    e.index - p.visit.index + hit.checks ≤ s.paid.length := by
  obtain ⟨d, _, _, _, index, _, sub⟩ := factorRoute reached finished
  simpa [index] using sub.length_le

/-- Before the first payment, every legal restore can show only the initial
cursor. This relates a policy's public transcript to its first paid choice. -/
private inductive Opening (choose : List View → Command) (v : View) : List View → Tick → Prop where
  | pay {vs t} : (choose vs).tick? = some t → Opening choose v vs t
  | edit {vs t} : (choose vs).tick? = none → Opening choose v (v :: vs) t → Opening choose v vs t

private theorem Opening.unique {choose v vs a b} (x : Opening choose v vs a)
    (y : Opening choose v vs b) : a = b := by
  induction x with
  | pay h => cases y <;> simp_all
  | edit h next ih => cases y <;> simp_all

private theorem paidPrefix {n steps : Nat} {choose : List View → Command} {s last : Session}
    (reached : run n choose steps s = some last) : ∃ tail, last.paid = s.paid ++ tail := by
  induction steps generalizing s with
  | zero => simp [run] at reached; exact ⟨[], by simp [reached]⟩
  | succ k ih =>
    obtain ⟨w, _, rest⟩ := Option.bind_eq_some_iff.mp reached
    obtain ⟨tail, eq⟩ := ih rest
    exact ⟨(choose s.views).tick?.toList ++ tail, by simpa [Session.record, List.append_assoc] using eq⟩

private theorem quietEdit {n : Nat} {cmd : Command} {w next : Walker} {origin : Cursor}
    (active : w.active = origin) (stock : ∀ c ∈ w.bank, c = origin)
    (free : cmd.tick? = none) (step : w.act n cmd = some next) :
    next.active = origin ∧ ∀ c ∈ next.bank, c = origin := by
  cases cmd with
  | pay _ => contradiction
  | save =>
    simp [Walker.act] at step
    subst next
    exact ⟨active, fun c mem => (List.mem_cons.mp mem).elim (fun eq => eq.trans active) (stock c)⟩
  | restore i =>
    cases slot : w.bank[i]? with
    | none => simp [Walker.act, slot] at step
    | some c =>
      simp [Walker.act, slot] at step
      subst next
      exact ⟨stock c (List.mem_of_getElem? slot), stock⟩

private theorem openingOfRun {n steps : Nat} {choose : List View → Command} {s last : Session}
    {origin : Cursor} {t : Tick} (empty : s.paid = []) (active : s.walker.active = origin)
    (stock : ∀ c ∈ s.walker.bank, c = origin) (reached : run n choose steps s = some last)
    (first : last.paid.head? = some t) : Opening choose (observe n origin) s.views t := by
  induction steps generalizing s with
  | zero => simp [run] at reached; simp [← reached, empty] at first
  | succ k ih =>
    obtain ⟨w, acted, rest⟩ := Option.bind_eq_some_iff.mp reached
    cases kind : (choose s.views).tick? with
    | none =>
      obtain ⟨same, bank⟩ := quietEdit active stock kind acted
      have later := ih (s := s.record n (choose s.views) w) (by simp [Session.record, empty, kind])
        same bank rest
      exact .edit kind (by simpa [Session.record, same] using later)
    | some op =>
      obtain ⟨tail, eq⟩ := paidPrefix rest
      simp [eq, Session.record, empty, kind] at first
      exact .pay (first ▸ kind)

/-- Equal initial observations and a common deterministic policy force
the same first paid tick, even after arbitrarily many free commands. -/
theorem commonFirstTick {n m i j : Nat} {a b : Point} {choose : List View → Command}
    {x y : Session} {t u : Tick} (same : observe n (.forward a) = observe m (.forward b))
    (left : run n choose i (.start n a) = some x) (right : run m choose j (.start m b) = some y)
    (xt : x.paid.head? = some t) (yu : y.paid.head? = some u) : t = u := by
  have first := openingOfRun rfl rfl (by simp [Session.start]) left xt
  have second := openingOfRun rfl rfl (by simp [Session.start]) right yu
  simp only [Session.start, same] at first second
  exact first.unique second

end Return.Serial
