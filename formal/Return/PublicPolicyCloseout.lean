import Return.PublicWordPolicy

namespace PublicPolicyCloseout
open Return Return.Serial Return.WordProbe

/-- Forward to the first ordinary queue turn, then continue the reversal. -/
def ordinary : List View → Command
  | .forward v :: _ =>
    match v.root with
    | none => .pay .advance
    | some r =>
      let action := onLookup (v.records.queue.contains (r, v.query.1 % r)) r
      if action = .turn then .pay .check else .pay .advance
  | _ => .pay .check

theorem ordinaryReceipts :
    receipt 7270029 ordinary 9 = some ⟨10,5,3,9,⟨0,0⟩⟩ ∧
    receipt 14544051 ordinary 27 = some ⟨26,7,3,27,⟨0,0⟩⟩ ∧
    receipt 69613643 ordinary 28 = some ⟨28,20,1903,28,⟨0,0⟩⟩ ∧
    receipt 69615995 ordinary 50 = some ⟨52,18,5,50,⟨0,0⟩⟩ := by decide +kernel

/-- Commit at F6 to 28 advances and start checking at F34. -/
def fixedF34 (views : List View) : Command :=
  if views.length ≤ 28 then .pay .advance else .pay .check

/-- Save F6, advance once, restore, then execute a distance chosen from word zero at F7. -/
def paidF6 (views : List View) : Command :=
  match views.reverse with
  | [_] => .save
  | [_, _] => .pay .advance
  | [_, _, _] => .restore 0
  | _ :: _ :: .forward probe :: _ :: later =>
    let distance := if word 64 0 probe.query.2 = 9 then 4 else 20
    if later.length < distance then .pay .advance else .pay .check
  | _ => .pay .check

theorem fixedAndPaidReceipts :
    receipt 7270029 fixedF34 32 = some ⟨34,4,3,32,⟨0,0⟩⟩ ∧
    receipt 14544051 fixedF34 52 = some ⟨34,24,87,52,⟨0,0⟩⟩ ∧
    receipt 7270029 paidF6 12 = some ⟨10,5,3,10,⟨1,1⟩⟩ ∧
    receipt 14544051 paidF6 30 = some ⟨26,7,3,28,⟨1,1⟩⟩ := by decide +kernel

theorem actions :
    (exactPrefix 7270029).map (fun z => (z.square.index,z.queueAction)) =
      [(6,.skip),(10,.turn)] ∧
    (exactPrefix 14544051).map (fun z => (z.square.index,z.queueAction)) =
      [(6,.skip),(26,.turn)] ∧
    (exactPrefix 69613643).map (fun z => (z.square.index,z.queueAction)) =
      [(20,.skip),(28,.turn)] ∧
    (exactPrefix 69615995).map (fun z => (z.square.index,z.queueAction)) =
      [(20,.skip),(44,.skip),(52,.turn)] := by decide +kernel

private theorem lower {n k budget : Nat} (empty : (prefixHandoff n k).map (timely n · budget) = some [])
    (choose : List View → Command) : ¬ WinsOn n budget choose := by
  obtain ⟨p, atPrefix, noSource⟩ := Option.map_eq_some_iff.mp empty
  have opening := prefixHandoff_sound atPrefix
  rintro ⟨steps, sess, src, hit, ran, finish, factor, bound⟩
  have fromPoint : run n choose steps (.start n p) = some sess := by
    simpa [play, opening] using ran
  have possible := includesWin fromPoint finish factor bound
  simp [noSource] at possible

theorem noEarlier (choose : List View → Command) :
    ¬ WinsOn 7270029 8 choose ∧ ¬ WinsOn 14544051 26 choose ∧
    ¬ WinsOn 69613643 27 choose ∧ ¬ WinsOn 69615995 49 choose := by
  exact ⟨lower (k := 6) (by decide +kernel) choose, lower (k := 6) (by decide +kernel) choose,
    lower (k := 20) (by decide +kernel) choose, lower (k := 20) (by decide +kernel) choose⟩

/-- After saving the handoff, inspect only bit 2 of the low machine word at F21.
    The other forward decision is the public square test on arrival. -/
def lowThenSquare : List View → Command
  | [_] => .save
  | [_, _] => .pay .advance
  | .forward v :: _ =>
    if v.index = 21 then
      if (word 64 0 v.query.2).testBit 2 then .pay .advance else .restore 0
    else if v.root.isSome then .pay .check else .restore 0
  | _ => .pay .check

private def summary (r : Receipt) := (r.index, r.checks, r.ticks, r.checkpoints.saves, r.checkpoints.restores)

/-- Evaluate the same receipt using a prefix certified to be the ordinary handoff. -/
private def fromPoint (n : Nat) (p : Point) (choose : List View → Command) (steps : Nat) : Option Receipt := do
  let session ← run n choose steps (.start n p)
  let .finished source hit := session.walker.active | none
  guard (proper n hit.divisor)
  return ⟨source.index, hit.checks, hit.divisor, session.paid.length, session.checkpoints⟩

private theorem receiptOfPrefix {n k steps : Nat} {choose : List View → Command} {x : Nat × Nat × Nat × Nat × Nat}
    (found : ((prefixHandoff n k).bind (fun p => fromPoint n p choose steps)).map summary = some x) :
    (receipt n choose steps).map summary = some x := by
  cases hp : prefixHandoff n k with
  | none => simp [hp] at found
  | some p =>
    have ordinaryStart := prefixHandoff_sound hp
    cases hr : run n choose steps (.start n p) with
    | none => simp [fromPoint, hp, hr] at found
    | some sess =>
      cases hc : sess.walker.active <;> simp [fromPoint, hp, hr, hc] at found
      simpa [receipt, play, ordinaryStart, hr, hc] using found

set_option maxRecDepth 16000 in
theorem lowAddressReceipts :
    (receipt (PublicWordPolicy.Three.input 0) lowThenSquare 12).map summary = some (22,9,11,1,0) ∧
    (receipt (PublicWordPolicy.Three.input 1) lowThenSquare 13).map summary = some (20,9,11,1,1) ∧
    (receipt (PublicWordPolicy.Three.input 2) lowThenSquare 13).map summary = some (20,10,11,1,1) := by
  exact ⟨receiptOfPrefix (k := 20) (by decide +kernel),
    receiptOfPrefix (k := 20) (by decide +kernel), receiptOfPrefix (k := 20) (by decide +kernel)⟩

end PublicPolicyCloseout
