import Return.DeadlineArithmetic
import Return.Serial

namespace Return.DeadlineFamily
open Certificate Poly Serial

private theorem cutoffGap {n s : Nat} (low : (8*s+1)*(8*s+1) ≤ 64*n)
    (high : 64*n < (8*s+8)*(8*s+8)) (missing : ∀ r, r*r ≠ 8*s+4) :
    cutoff n = (8*s+1).sqrt := by
  let x := (64*n).sqrt
  have left : 8*s+1 ≤ x := PrefixFamily.le_sqrt_of_square_le low
  have right : x < 8*s+8 := PrefixFamily.sqrt_lt_of_lt_square high
  change x.sqrt = _
  have lo := PrefixFamily.le_sqrt_of_square_le (Nat.le_trans (Nat.sqrt_le (8*s+1)) left)
  apply Nat.le_antisymm _ lo
  apply Nat.le_of_not_lt
  intro bigger
  have crosses := Nat.lt_of_not_ge (fun h : x.sqrt*x.sqrt ≤ 8*s+1 =>
    (Nat.not_le_of_lt bigger) (PrefixFamily.le_sqrt_of_square_le h))
  have cap := Nat.sqrt_le x
  have residues : ∀ r : Fin 8, r.val*r.val % 8 = 0 ∨ r.val*r.val % 8 = 1 ∨ r.val*r.val % 8 = 4 := by decide
  have mods := residues ⟨x.sqrt%8, Nat.mod_lt _ (by decide)⟩
  change (x.sqrt%8)*(x.sqrt%8)%8 = 0 ∨ _ at mods
  simp only [← Nat.mul_mod] at mods
  exact missing x.sqrt (by omega)

theorem commonCutoff (j : Nat) (h : Side) : cutoff (radicand (input j h)) = (8*s j+1).sqrt := by
  let low := add (scale 8 sqrtPoly) [1]
  let high := add (scale 8 sqrtPoly) [8]
  have cert : le (mul low low) (scale 64 (inputPoly h)) = true ∧
      lt (scale 64 (inputPoly h)) (mul high high) = true := by cases h <;> decide +kernel
  have miss : nonsquare 11 (add (scale 8 sqrtPoly) [4]) = true := by decide +kernel
  rw [radicand_eq]
  exact cutoffGap (by simpa [s, input, low] using le_sound cert.1 j)
    (by simpa [s, input, high] using lt_sound cert.2 j)
    (fun r => by simpa [s] using nonsquare_sound miss j r)

theorem room (j : Nat) (h : Side) : 31 < 2 * cutoff (radicand (input j h)) + 2 := by
  rw [commonCutoff]
  have bound := le_sound (by decide +kernel : le [256] (add (scale 8 sqrtPoly) [1]) = true) j
  have cap : 16 ≤ (8 * s j + 1).sqrt :=
    PrefixFamily.le_sqrt_of_square_le (by simpa [s] using bound)
  omega

private theorem writeCert (h : Side) : ∀ x : Fin 19,
    let q := (row h (x.val+1)).q
    lt (scale 64 (inputPoly h)) (mul (mul q q) (mul q q)) = true := by cases h <;> decide +kernel

theorem emptyBefore (j : Nat) (h : Side) {i : Nat} (lo : 1 ≤ i) (hi : i < 20) :
    (⟨[], []⟩ : Records).depart (cutoff (radicand (input j h))) .literal (visit j h i).form = ⟨[], []⟩ := by
  have big := lt_sound (writeCert h ⟨i-1, by omega⟩) j
  simp only [show i-1+1=i by omega, eval_scale, eval_mul] at big
  have bound := PrefixFamily.sqrt_lt_of_lt_square (PrefixFamily.sqrt_lt_of_lt_square big)
  change cutoff (input j h) < (visit j h i).form.q at bound
  rw [radicand_eq]
  let q := (visit j h i).form.q
  change cutoff (input j h) < q at bound
  have queue : ¬2 * key q ≤ cutoff (input j h) := by unfold key; split <;> omega
  have list : ¬(if q % 2 = 0 then q else 2*q) < cutoff (input j h) := by split <;> omega
  simp [Records.depart, queueEntry?, ListRule.coefficient?, ← show q = (visit j h i).form.q from rfl,
    queue, list]

private theorem rootLarge {h : Side} {i : Nat} {r : Poly} (found : rootPoly h i = some r) (j : Nat) :
    1 < eval j r := by
  unfold rootPoly at found
  split at found
  · simp at found; simp [← found]
  · split at found
    · simp at found; rw [← found]
      exact lt_sound (by decide +kernel : lt [1] (inverse .second22).root = true) j
    · contradiction

theorem noPeriod (j : Nat) (h : Side) {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 31) :
    ((visit j h i).square?).any (·.root == 1) = false := by
  rw [eligible j h lo hi]
  cases r : rootPoly h i with
  | none => rfl
  | some root => simp [square, Nat.ne_of_gt (rootLarge r j)]

def start (j : Nat) (h : Side) : Point := ⟨visit j h 20, 1, ⟨[], []⟩⟩

private theorem firstSnapshot {n : Nat} {pre tail : List Visit} {v : Visit} {e : Square}
    (path : forward n = pre ++ v :: tail) (query : v.square? = some e)
    (prior : ∀ w ∈ pre, w.square? = none ∧
      (⟨[], []⟩ : Records).depart (cutoff (radicand n)) .literal w.form = ⟨[], []⟩) :
    handoff? n = some ⟨⟨e.index, e.form⟩, 1, ⟨[], []⟩⟩ := by
  unfold handoff? exactPrefix snapshots
  rw [path]
  clear path
  induction pre with
  | nil => simp [collectSnapshots, query, exactPrefix.throughStop]
  | cons w ws ih =>
    obtain ⟨absent, silent⟩ := prior w List.mem_cons_self
    simp only [List.cons_append, collectSnapshots, absent, silent]
    apply ih (fun _ mem => prior _ (List.mem_cons_of_mem _ mem))

theorem ordinaryHandoff (j : Nat) (h : Side) : handoff? (input j h) = some (start j h) := by
  obtain ⟨tail, trace⟩ := forwardSegment (n := input j h) (count := 20) (fun i => (visit j h i).form)
    (by have := room j h; omega) (opening j h)
    (fun i lo hi => by rw [radicand_eq, inputSqrt]; exact forwardStep j h lo (by omega))
    (fun i lo hi period => by
      obtain ⟨even, one⟩ := period
      have bad := noPeriod j h lo (by omega)
      change ((⟨i, (visit j h i).form⟩ : Visit).square?).any _ = false at bad
      simp [Visit.square?, even, one, guard, show Nat.sqrt 1 = 1 by decide] at bad)
  have cut : List.range' 1 20 = List.range' 1 19 ++ [20] := by decide
  rw [cut, List.map_append, List.append_assoc] at trace
  have arrive := firstSnapshot (pre := (List.range' 1 19).map (visit j h))
    (v := visit j h 20) (e := square j h 20 [3]) (tail := tail) trace
    (by rw [eligible j h (by decide) (by decide)]; rfl)
  apply arrive
  intro w mem
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp mem
  have range := List.mem_range'_1.mp inside
  exact ⟨by rw [eligible j h (by omega) (by omega)]; simp [rootPoly, show i ≠ 20 by omega,
    show i ≠ 22 by omega], emptyBefore j h (by omega) (by omega)⟩

/-- The controller may pass a square. Track the actual serial cursor without
assuming anything about the records it accumulates after the handoff. -/
theorem advanceSegment (j : Nat) (h : Side) {i : Nat} (d : Nat) {p : Point}
    (here : p.visit = visit j h i) (lo : 1 ≤ i) (hi : i+d ≤ 31) :
    ∃ q, forwardAt (input j h) d p = some q ∧ q.visit = visit j h (i+d) := by
  induction d generalizing i p with
  | zero => exact ⟨p, rfl, here⟩
  | succ d ih =>
    have cap := room j h
    have legal : p.visit.index < 2 * cutoff (radicand (input j h)) + 2 := by
      rw [here]; change i < _; omega
    have cont : p.visit.square?.any (·.root == 1) = false := here ▸ noPeriod j h lo (by omega)
    have can : (p.next? (input j h)).isSome := by simp [Point.next?, legal, cont, guard]
    obtain ⟨next, step⟩ := Option.isSome_iff_exists.mp can
    have there : next.visit = visit j h (i+1) := by
      simp [Point.next?, legal, cont, guard] at step
      rw [← step, here]
      simp only [radicand_eq, inputSqrt]
      exact congrArg (Visit.mk (i+1)) (forwardStep j h lo (by omega))
    obtain ⟨q, reached, eq⟩ := ih there (by omega) (by omega)
    exact ⟨q, by simp [forwardAt, step, reached], by simpa [Nat.add_right_comm, Nat.add_assoc] using eq⟩

end Return.DeadlineFamily
