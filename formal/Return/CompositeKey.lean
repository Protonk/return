import Return.PrimeKey
import Return.Examples

namespace Return.PrimeKey

structure BitSnapshot where
  square : Square
  queue : List (Nat × Bool)
  deriving Repr, DecidableEq

def BitSnapshot.action (s : BitSnapshot) : Action := bitLookup s.queue s.square.lookupPair

/-- Try the same bit at every key. This walker stores only (key, bit) on
departure and consumes through its own first match. Include its first stop. -/
def bitWalk (n : Nat) : List BitSnapshot :=
  walk (cutoff (radicand n)) (forward n) []
where
  walk (limit : Nat) : List Visit → List (Nat × Bool) → List BitSnapshot
    | [], _ => []
    | v :: rest, queue =>
      let write := (bitEntry? limit v.form).toList
      match v.square? with
      | none => walk limit rest (queue ++ write)
      | some e =>
        let s : BitSnapshot := ⟨e, queue⟩
        s :: (if s.action = .skip then
                walk limit rest (consume queue (compress e.lookupPair) ++ write)
              else [])

theorem departure25853 :
    let n := 25853
    let f : Form := ⟨394, 214, 15⟩
    (forward n)[25]? = some ⟨26, f⟩ ∧
    queueEntry? (cutoff (radicand n)) f = some (15, 4) ∧
    bitEntry? (cutoff (radicand n)) f = some (15, false) := by decide +kernel

/-- Both observers reach F₃₈. The bit queue has a live match and the exact
queue turns. Its first factor comes from reverse equality number twenty. -/
theorem compositeFalseMatch :
    let n := 25853
    let e : Square := ⟨38, ⟨193, 91, 225⟩, 15⟩
    let exact : Snapshot := ⟨e, 3, ⟨[(15, 4)], [17, 7, 15]⟩⟩
    let bits : BitSnapshot := ⟨e, [(15, false)]⟩
    (snapshots n)[2]? = some exact ∧ (bitWalk n)[2]? = some bits ∧
    e.lookupPair = (15, 1) ∧ bits.action = .skip ∧ exact.queueAction = .turn ∧
    reverseSquare n e = .returned ⟨20, 206, 206, 103, 103⟩ ∧
    factorStop? n Snapshot.queueAction = some ⟨38, 20, 103⟩ ∧ 103 * 251 = n := by
  decide +kernel

theorem signsAt15 :
    let t := 4
    let u := 1
    upperHalf 15 t = false ∧ upperHalf 15 u = false ∧
    t * t % 15 = 1 ∧ u * u % 15 = 1 ∧ radicand 25853 % 15 = 1 ∧
    t % 3 = u % 3 ∧ t % 5 ≠ u % 5 ∧ (t + u) % 5 = 0 := by decide +kernel

/-- After skipping F₃₈ the bit walker makes sixteen more advances. Its own
first turn returns 1 on check twenty-six. -/
theorem afterFalseMatch :
    let n := 25853
    let e : Square := ⟨54, ⟨177, 109, 225⟩, 15⟩
    (bitWalk n).map (fun s => (s.square.index, s.action)) =
      [(14, .skip), (24, .skip), (38, .skip), (54, .turn)] ∧
    (bitWalk n).getLast? = some ⟨e, [(19, false), (5, false)]⟩ ∧
    reverseSquare n e = .returned ⟨26, 227, 227, 1, 1⟩ := by decide +kernel

end Return.PrimeKey
