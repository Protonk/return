import Return.LocalSigns
import Return.QueueWalk

namespace Return.LocalSigns

private def Written (n : Nat) (a : Entry) : Prop :=
  ∃ f : Form, f.Invariant (radicand n) ∧ queueEntry? (cutoff (radicand n)) f = some a

private theorem entryComparison {n : Nat} {a : Entry} {e : Square}
    (odd : n % 2 = 1) (free : Squarefree n) (written : Written n a)
    (valid : e.form.Invariant (radicand n)) (sq : e.form.q = e.root * e.root) :
    (encode a == encode e.lookupPair) = (a == e.lookupPair) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  refine ⟨fun bits => ?_, congrArg encode⟩
  obtain ⟨f, inv, write⟩ := written
  simp only [queueEntry?] at write
  split at write
  · obtain rfl := Option.some.inj write
    have keyEq : key f.q = e.root := congrArg Prod.fst bits
    have equal := congrArg Prod.snd bits
    change signs (key f.q) (f.p % key f.q) = signs e.root (e.form.p % e.root) at equal
    rw [keyEq] at equal
    obtain ⟨rootOdd, unit⟩ := rootOddCoprime odd free valid sq
    have pos : 0 < e.root := by omega
    have before := PrimeKey.squareModRadicand inv (PrimeKey.key_dvd f.q)
    rw [keyEq] at before
    have after := PrimeKey.squareModRadicand valid (sq ▸ Nat.dvd_mul_right e.root e.root)
    exact Prod.ext keyEq (keyEq ▸ (signsEqIff rootOdd unit (Nat.mod_lt _ pos)
      (Nat.mod_lt _ pos) before after).mp equal)
  · contradiction

private theorem aligned {wanted : Entry} (q : List Entry)
    (pointwise : ∀ a ∈ q, (encode a == encode wanted) = (a == wanted)) :
    (q.map encode).findIdx? (· == encode wanted) = q.findIdx? (· == wanted) ∧
    (q.map encode).dropWhile (· != encode wanted) = (q.dropWhile (· != wanted)).map encode := by
  induction q with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have head := pointwise x List.mem_cons_self
    obtain ⟨index, suffix⟩ := ih (fun a h => pointwise a (List.mem_cons_of_mem _ h))
    simp only [bne] at suffix
    simp only [List.map_cons, List.findIdx?_cons, List.dropWhile_cons, bne, head, index, suffix]
    cases x == wanted <;> simp

private theorem firstAndConsume {n : Nat} {q : List Entry} {e : Square} (odd : n % 2 = 1)
    (free : Squarefree n) (sources : ∀ a ∈ q, Written n a)
    (valid : e.form.Invariant (radicand n)) (sq : e.form.q = e.root * e.root) :
    (q.map encode).findIdx? (· == encode e.lookupPair) = q.findIdx? (· == e.lookupPair) ∧
    consume (q.map encode) (encode e.lookupPair) = (consume q e.lookupPair).map encode := by
  obtain ⟨idx, suffix⟩ := aligned q (fun a h => entryComparison odd free (sources a h) valid sq)
  refine ⟨idx, ?_⟩
  unfold consume consumeBy
  simp only [bne] at suffix
  rw [suffix]
  cases q.dropWhile (fun a => !(a == e.lookupPair)) <;> rfl

/-- Positions start at zero. A miss returns none. Both conclusions concern the
actual live queue on an odd squarefree input. -/
theorem firstMatchAndConsume {n : Nat} {s : Snapshot} (odd : n % 2 = 1) (free : Squarefree n)
    (seen : s ∈ snapshots n) :
    let q := s.records.queue
    let w := s.square.lookupPair
    (q.map encode).findIdx? (· == encode w) = q.findIdx? (· == w) ∧
    consume (q.map encode) (encode w) = (consume q w).map encode := by
  obtain ⟨⟨v, hv, tested⟩, sources⟩ := snapshotSources seen
  obtain ⟨form, sq⟩ := Visit.square?_spec tested
  apply firstAndConsume odd free _ (form ▸ forwardInvariant odd v hv) sq
  intro a live
  obtain ⟨depart, hd, write⟩ := sources a live
  exact ⟨depart.form, forwardInvariant odd depart hd, write⟩

def encodeArrival (a : Arrival Entry) : Arrival (Nat × List Bool) := ⟨a.visit, a.queue.map encode⟩

private theorem departSources {n : Nat} {v : Visit} {q : List Entry} (test : Option Square)
    (hv : v.form.Invariant (radicand n)) (sources : ∀ a ∈ q, Written n a) :
    ∀ a ∈ exactRule.depart (cutoff (radicand n)) v test q, Written n a := by
  intro a h
  rcases List.mem_append.mp h with old | new
  · cases test with
    | none => exact sources a old
    | some e => exact sources a (consume_subset q e.lookupPair old)
  · refine ⟨v.form, hv, ?_⟩
    simpa [exactRule, encodedRule] using Option.mem_toList.mp new

/-- Two independent walks with the same forward input. Each tests its own
queue, removes its own prefix, and performs its own departure write. -/
theorem independentWalk {n : Nat} (odd : n % 2 = 1) (free : Squarefree n) :
    arrivals (encodedRule encode) n = (arrivals exactRule n).map encodeArrival := by
  exact scan (forward n) [] (forwardInvariant odd) (by simp)
where
  scan (vs : List Visit) (q : List Entry)
      (valid : ∀ v ∈ vs, v.form.Invariant (radicand n)) (sources : ∀ a ∈ q, Written n a) :
      arrivalsFrom (encodedRule encode) (cutoff (radicand n)) vs (q.map encode) =
        (arrivalsFrom exactRule (cutoff (radicand n)) vs q).map encodeArrival := by
    induction vs generalizing q with
    | nil => rfl
    | cons v rest ih =>
      have here := valid v List.mem_cons_self
      have later : ∀ w ∈ rest, w.form.Invariant (radicand n) :=
        fun w h => valid w (List.mem_cons_of_mem _ h)
      have next := ih _ later (departSources v.square? here sources)
      simp only [arrivalsFrom, List.map_cons, encodeArrival, List.cons.injEq, true_and]
      cases test : v.square? with
      | none =>
        simp only [test] at next
        simpa [QueueRule.depart, exactRule, encodedRule, Option.toList_map] using next
      | some e =>
        obtain ⟨form, sq⟩ := Visit.square?_spec test
        obtain ⟨index, suffix⟩ := firstAndConsume odd free sources (form ▸ here) sq
        have action : (encodedRule encode).action (q.map encode) e = exactRule.action q e :=
          congrArg (fun i : Option Nat => onLookup i.isSome e.root) index
        simp only [test] at next
        simp only [Option.any_some, action]
        split
        · rfl
        · change arrivalsFrom _ _ rest (consume (q.map encode) (encode e.lookupPair) ++ _) = _
          rw [suffix]
          simpa [QueueRule.depart, exactRule, encodedRule, consumeBy_eq, Option.toList_map] using next

/-- At square queries this is the original snapshot sequence, including
the ordinary exact stop, with just the entry residues encoded. -/
theorem compressedSquares {n : Nat} (odd : n % 2 = 1) (free : Squarefree n) :
    (arrivals (encodedRule encode) n).filterMap squareQueue? =
      (exactPrefix n).map (fun s => (s.square, s.records.queue.map encode)) := by
  let project := fun (x : Square × List Entry) => (x.1, x.2.map encode)
  have projected := congrArg (List.map project) (exactArrivals n)
  rw [independentWalk odd free]
  simpa [project, squareQueue?, encodeArrival, List.map_filterMap, List.filterMap_map,
    List.map_map, Option.map_map, Function.comp_def] using projected

theorem fourSignsAt15 : primeDivisors 15 = [3, 5] ∧
    [1, 4, 11, 14].map (signs 15) =
      [[false, false], [false, true], [true, false], [true, true]] := by decide +kernel

/-- At F₄₀ the sign modulo five alone selects position zero. Exact equality
and the complete sign list select position one. -/
theorem wrongFirst7433 :
    let w : Entry := (15, 14)
    let q : List Entry := [(15, 4), (15, 14), (15, 1), (15, 11), (9, 4)]
    let onlyFive := fun a : Entry => (a.1, PrimeKey.upperHalf 5 (a.2 % 5))
    ((arrivals exactRule 7433).find? (·.visit.index == 40)).map (fun a => (a.visit.form, a.queue)) =
      some (⟨18, 104, 225⟩, q) ∧
    ((arrivals (encodedRule onlyFive) 7433).find? (·.visit.index == 40)).map (·.queue) =
      some (q.map onlyFive) ∧
    exactRule.action q ⟨40, ⟨18, 104, 225⟩, 15⟩ = .skip ∧
    (encodedRule onlyFive).action (q.map onlyFive) ⟨40, ⟨18, 104, 225⟩, 15⟩ = .skip ∧
    (104 % 15 = w.2) ∧ q.findIdx? (· == w) = some 1 ∧
    (q.map onlyFive).findIdx? (· == onlyFive w) = some 0 ∧
    (q.map encode).findIdx? (· == encode w) = some 1 ∧
    consume (q.map onlyFive) (onlyFive w) = (q.drop 1).map onlyFive ∧
    consume q w = [(15, 1), (15, 11), (9, 4)] := by decide +kernel

end Return.LocalSigns
