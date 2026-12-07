import Return.Walk

namespace Return

abbrev Entry := Nat × Nat

def queueEntry? (limit : Nat) (f : Form) : Option Entry :=
  let g := key f.q
  if 2 * g ≤ limit then some (g, f.p % g) else none

inductive ListRule where
  | literal
  | normalizedKeys
  deriving Repr, DecidableEq

/-- §3.5 tests the raw coefficient with a strict inequality. The comparison
variant stores keys under precisely the inclusive §3.3 enqueue condition. -/
def ListRule.coefficient? (rule : ListRule) (limit : Nat) (f : Form) : Option Nat :=
  match rule with
  | .literal =>
    let weight := if f.q % 2 = 0 then f.q else 2 * f.q
    if weight < limit then some f.q else none
  | .normalizedKeys => (queueEntry? limit f).map Prod.fst

structure Records where
  queue : List Entry
  coefficients : List Nat
  deriving Repr, DecidableEq

def Records.depart (records : Records) (limit : Nat) (rule : ListRule) (f : Form) : Records :=
  ⟨records.queue ++ (queueEntry? limit f).toList,
   records.coefficients ++ (rule.coefficient? limit f).toList⟩

def Square.lookupPair (e : Square) : Entry := (e.root, e.form.p % e.root)

def consumeBy {α : Type u} (queue : List α) (isMatch : α → Bool) : List α :=
  match queue.dropWhile (fun a => !isMatch a) with
  | [] => queue
  | _ :: tail => tail

/-- A miss preserves the queue. A hit removes everything through its first match. -/
def consume {α : Type u} [BEq α] (queue : List α) (wanted : α) : List α :=
  consumeBy queue (· == wanted)

structure Snapshot where
  square : Square
  ordinal : Nat
  records : Records
  deriving Repr, DecidableEq

def collectSnapshots (limit : Nat) (rule : ListRule) : List Visit → Nat → Records → List Snapshot
  | [], _, _ => []
  | v :: rest, ordinal, records =>
    match v.square? with
    | none => collectSnapshots limit rule rest ordinal (records.depart limit rule v.form)
    | some e =>
      let after := { records with queue := consume records.queue e.lookupPair }
      ⟨e, ordinal, records⟩ ::
        collectSnapshots limit rule rest (ordinal + 1) (after.depart limit rule v.form)

/-- Snapshot on arrival, then consume the match, then record the departing
form. Each observer below selects its own stopping point on this sequence. -/
def snapshots (n : Nat) (rule : ListRule := .literal) : List Snapshot :=
  collectSnapshots (cutoff (radicand n)) rule (forward n) 1 ⟨[], []⟩

inductive Action where
  | turn | skip | period
  deriving Repr, DecidableEq

def onLookup (hit : Bool) (r : Nat) : Action :=
  if hit then (if r = 1 then .period else .skip) else .turn

def Snapshot.queueAction (s : Snapshot) : Action :=
  onLookup (s.records.queue.contains s.square.lookupPair) s.square.root

def Snapshot.listAction (s : Snapshot) : Action :=
  onLookup (s.records.coefficients.contains s.square.root) s.square.root

theorem consume_subset (queue : List Entry) (wanted : Entry) : consume queue wanted ⊆ queue := by
  unfold consume consumeBy
  split
  · exact List.Subset.refl _
  · rename_i head tail cut
    intro entry h
    apply List.dropWhile_subset (fun a => !(a == wanted))
    rw [cut]
    exact List.mem_cons_of_mem head h

/-- Trace a square to its eligibility test and each live queue entry to an
actual departure. This includes entries surviving deletion through a match. -/
theorem snapshotSources {n : Nat} {rule : ListRule} {s : Snapshot} (seen : s ∈ snapshots n rule) :
    (∃ v ∈ forward n, v.square? = some s.square) ∧
    ∀ a ∈ s.records.queue, ∃ v ∈ forward n, queueEntry? (cutoff (radicand n)) v.form = some a := by
  exact scan (List.Subset.refl _) (by simp) seen
where
  scan {visits : List Visit} {ordinal : Nat} {records : Records} (within : visits ⊆ forward n)
      (prior : ∀ a ∈ records.queue, ∃ v ∈ forward n, queueEntry? (cutoff (radicand n)) v.form = some a)
      (found : s ∈ collectSnapshots (cutoff (radicand n)) rule visits ordinal records) :
      (∃ v ∈ forward n, v.square? = some s.square) ∧
      ∀ a ∈ s.records.queue, ∃ v ∈ forward n, queueEntry? (cutoff (radicand n)) v.form = some a := by
    induction visits generalizing ordinal records with
    | nil => simp [collectSnapshots] at found
    | cons v rest ih =>
      have here := within List.mem_cons_self
      have later : rest ⊆ forward n := fun _ h => within (List.mem_cons_of_mem v h)
      have depart (before : Records) (old : ∀ a ∈ before.queue,
          ∃ w ∈ forward n, queueEntry? (cutoff (radicand n)) w.form = some a) :
          ∀ a ∈ (before.depart (cutoff (radicand n)) rule v.form).queue,
            ∃ w ∈ forward n, queueEntry? (cutoff (radicand n)) w.form = some a := by
        intro a live
        rcases List.mem_append.mp live with carried | written
        · exact old a carried
        · exact ⟨v, here, Option.mem_toList.mp written⟩
      simp only [collectSnapshots] at found
      split at found
      · exact ih later (depart records prior) found
      · rename_i e tested
        rcases List.mem_cons.mp found with rfl | next
        · exact ⟨⟨v, here, tested⟩, prior⟩
        · apply ih later _ next
          apply depart
          exact fun a h => prior a (consume_subset _ _ h)

/-- Include the terminal square of the ordinary exact run. -/
def exactPrefix (n : Nat) : List Snapshot := throughStop (snapshots n)
where
  throughStop : List Snapshot → List Snapshot
    | [] => []
    | s :: rest => s :: (if s.queueAction = .skip then throughStop rest else [])

theorem exactPrefix_subset (n : Nat) : exactPrefix n ⊆ snapshots n := by
  unfold exactPrefix
  generalize snapshots n = xs
  induction xs with
  | nil => exact List.Subset.refl _
  | cons x xs ih =>
    intro a ha
    change a ∈ x :: (if x.queueAction = .skip then _ else []) at ha
    rcases List.mem_cons.mp ha with rfl | later
    · exact List.mem_cons_self
    · split at later
      · exact List.mem_cons_of_mem _ (ih later)
      · exact False.elim (List.not_mem_nil later)

end Return
