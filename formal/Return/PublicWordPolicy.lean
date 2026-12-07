import Return.WordProbeWitness

/-! Public completions, timely source sets and word tests for `public_word_policy.py`. -/

namespace PublicWordPolicy
open Return Return.Serial Return.WordProbe
set_option maxRecDepth 16000

def f6 : PublicForm :=
  ⟨887, 3813, 174, 6, 1, (3810, 121), some 11, ⟨[(11, 4)], [22]⟩⟩
def f7 : PublicForm :=
  ⟨887, 3813, 174, 7, 2, (3813, 0), none, ⟨[], [22]⟩⟩
def f20 : PublicForm :=
  ⟨531, 8343, 258, 20, 1, (8315, 49), some 7, ⟨[(7, 6)], [14]⟩⟩
def f21 : PublicForm :=
  ⟨531, 8343, 258, 21, 2, (8296, 0), none, ⟨[(49, 34)], [14, 49]⟩⟩

/-- Check every fresh coefficient in the interval given by the public integer square root. -/
def completions (v : PublicForm) : List Nat :=
  let s := v.sqrt
  let (p, q) := v.query
  let nextP := (s+p)/q*q-p
  let lo := (s*s+1-nextP^2+q-1)/q
  let hi := (s*s+2*s-nextP^2)/q
  (List.range' lo (hi+1-lo)).filterMap fun fresh => do
    let d := nextP^2 + q*fresh
    let n := inputOfD d
    guard (n % 2 == 1 && radicand n == d)
    let point ← handoff? n
    guard (publicForm n point == v)
    return n

/-- Public enumeration retains every odd input that reaches the given ordinary handoff. -/
theorem retainsInput {n : Nat} {pt : Point} (odd : n % 2 = 1) (first : handoff? n = some pt) :
    n ∈ completions (publicForm n pt) := by
  let s := (radicand n).sqrt
  let f := pt.visit.form
  let q := f.q
  let pp := (s+f.p)/q*q-f.p
  let x := (advance s f).q
  obtain ⟨pos, conserved⟩ := consecutiveInvariant odd (handoffVisit first)
  change 0 < q at pos
  have eq : pp^2 + q*x = radicand n := by
    rw [Nat.pow_two]
    exact conserved
  have lower : s*s < radicand n := radicandGap odd
  have upper : radicand n ≤ s*s+2*s := by
    have h : radicand n < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    simp only [Nat.succ_mul, Nat.mul_succ] at h
    omega
  have lo : (s*s+1-pp^2+q-1)/q ≤ x := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul pos).2
    rw [Nat.succ_mul, Nat.mul_comm x q]
    omega
  have hi : x ≤ (s*s+2*s-pp^2)/q := by
    apply (Nat.le_div_iff_mul_le pos).2
    rw [Nat.mul_comm x q]
    omega
  apply List.mem_filterMap.mpr
  refine ⟨x, List.mem_range'_1.mpr ⟨lo, ?_⟩, ?_⟩
  · change x < (s*s+1-pp^2+q-1)/q + ((s*s+2*s-pp^2)/q + 1 - (s*s+1-pp^2+q-1)/q)
    omega
  · change (do
      let d := pp^2+q*x
      let m := inputOfD d
      guard (m % 2 == 1 && radicand m == d)
      let point ← handoff? m
      guard (publicForm m point == publicForm n pt)
      return m) = some n
    simp [eq, inputOfRadicand odd, odd, first, guard]

theorem completeTables :
    completions f6 = [7270029, 14544051] ∧
    completions f20 = [69613643, 69615995] := by decide +kernel

/-- The full timely lists come from the ordinary handoff and the legal paid probe. -/
theorem atCommonDeadline :
    sample 7270029 6 52 = some ⟨f6, f7, ⟨9, [4, 16, 28, 32]⟩⟩ ∧
    sample 14544051 6 52 = some ⟨f6, f7, ⟨42, [20, 28]⟩⟩ ∧
    sample 69613643 20 70 = some ⟨f20, f21, ⟨16123, [8, 38]⟩⟩ ∧
    sample 69615995 20 70 = some ⟨f20, f21, ⟨16171, [32, 38]⟩⟩ := by decide +kernel

def returnAt (n prefixLength distance time : Nat) : Option (Nat × Nat) := do
  let p ← prefixHandoff n prefixLength
  let q ← forwardAt n distance p
  let sq ← q.visit.square?
  let .returned hit := reverseSquare n sq (time-distance) | none
  guard (proper n hit.divisor)
  return (distance + hit.checks, hit.divisor)

theorem timesAndDivisors :
    [4, 16, 28, 32].map (fun d => returnAt 7270029 6 d 52) =
      [some (9, 3), some (23, 3), some (32, 3), some (52, 9)] ∧
    [20, 28].map (fun d => returnAt 14544051 6 d 52) = [some (27, 3), some (52, 87)] ∧
    [8, 38].map (fun d => returnAt 69613643 20 d 70) = [some (28, 1903), some (68, 233)] ∧
    [32, 38].map (fun d => returnAt 69615995 20 d 70) = [some (50, 5), some (70, 1915)] := by
  decide +kernel

/-- Through tick 51 the two inputs have disjoint timely source sets. At 52 they share distance 28. -/
theorem beforeCommonSource :
    (prefixHandoff 7270029 6).map (timely 7270029 · 51) = some [4, 16, 28] ∧
    (prefixHandoff 14544051 6).map (timely 14544051 · 51) = some [20] := by decide +kernel

namespace Three
def t := 4215553272901813227513044626825828318913398829351323840
def s := 2364 + 36*13453520*t*(90 + 414510056*t)
def input (i : Nat) :=
  let (k, y) := Sixteen.tails[i]!
  ((s*y+k)^2 - 9)/y^2
def fresh (i : Nat) := (input i - (s-5)^2)/9
def limit := 5342399064578066902361276218785305990699604555346515536878936500
def before : PublicForm := ⟨888, s, limit, 20, 1, (s-7, 9), some 3, ⟨[], []⟩⟩
def afterMasked : PublicForm := ⟨888, s, limit, 21, 2, (s-5, 0), none, ⟨[(9, 8)], [9]⟩⟩

theorem observations : ∀ i : Fin 3,
    sample (input i) 20 11 =
      some ⟨before, afterMasked, ⟨fresh i, if i.val = 0 then [2] else [0]⟩⟩ := by decide +kernel

theorem addressTests :
    word 64 0 (fresh 0) = word 64 0 (fresh 1) ∧
    word 64 1 (fresh 0) = word 64 1 (fresh 2) ∧
    [0, 1, 2].map (fun i => word 64 2 (fresh i)) =
      [0x8f15d877b79472b5, 0xbb05c6084ddfd822, 0xf54edfd16155235a] := by decide +kernel
end Three
end PublicWordPolicy
