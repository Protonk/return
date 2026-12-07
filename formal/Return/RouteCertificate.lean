import Return.Walk

namespace Return.RouteCertificate

/-- A proposed continued-fraction digit supplies the quotient in the usual recurrence. -/
def nextForm (a : Nat) (f : Form) : Form :=
  let p := a * f.q - f.p
  ⟨f.q, p, f.prevQ + a * f.p - a * p⟩

abbrev DigitOK (D s a : Nat) (f : Form) : Prop :=
  let g := nextForm a f
  0 < a ∧ 0 < f.q ∧ f.p ≤ a * f.q ∧ a * f.q ≤ s + f.p ∧ s + f.p < a * f.q + f.q ∧
    g.p ≠ f.p ∧ 0 < g.q ∧ g.p * g.p + f.q * g.q = D

theorem digitStep {D s a : Nat} {f : Form} (ok : DigitOK D s a f) (n : Nat) :
    reverseStep n D s f = .more (nextForm a f) := by
  let g := nextForm a f
  obtain ⟨_, pos, _, lo, hi, diff, positive, inv⟩ := ok
  change g.p ≠ f.p at diff
  change 0 < g.q at positive
  change g.p * g.p + f.q * g.q = D at inv
  have floor : (s + f.p) / f.q = a := Nat.div_eq_of_lt_le lo (by simpa [Nat.add_mul] using hi)
  have nonzero := Nat.mul_pos pos positive
  have gap : D - g.p * g.p = f.q * g.q := by omega
  have small : g.p * g.p < D := by omega
  have completed : completeForm? D f.q g.p = some g := by
    simp [completeForm?, guard, Nat.ne_of_gt pos, small, gap, Nat.mul_div_cancel_left _ pos]
    rfl
  change reverseStep n D s f = .more g
  simp only [reverseStep, floor, show a * f.q - f.p = g.p by rfl, if_neg diff, completed]

def applyDigits (D s : Nat) : List Nat → Form → Option Form
  | [], f => some f
  | a :: rest, f => if DigitOK D s a f then applyDigits D s rest (nextForm a f) else none

/-- Any accepted word followed by an outgoing symmetry certifies the first hit,
    including its exact ordinal. The construction of the word is unrestricted. -/
theorem firstHit {n D s : Nat} {g : Form} {p p' q factor : Nat}
    (hit : reverseStep n D s g = .symmetry p p' q factor) (word : List Nat)
    {f : Form} (accepted : applyDigits D s word f = some g) (done : Nat) :
    reverseChecks n D s (word.length + 1) done f =
      .returned ⟨done + word.length + 1, p, p', q, factor⟩ := by
  induction word generalizing f done with
  | nil =>
    simp [applyDigits] at accepted
    simp [accepted, reverseChecks, hit]
  | cons a tail ih =>
    simp only [applyDigits] at accepted
    split at accepted
    next ok =>
      simpa [reverseChecks, digitStep ok n, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih accepted (done + 1)
    next => contradiction

/-- Rows of the ordered product of the Euclidean digit matrices. -/
def rows : List Nat → (Nat × Nat) × (Nat × Nat)
  | [] => ((1, 0), (0, 1))
  | a :: tail =>
    let (top, bot) := rows tail
    ((a * top.1 + bot.1, a * top.2 + bot.2), top)

theorem words473 :
    rows [1, 1, 2] = ((5, 2), (3, 1)) ∧
    rows [1, 19, 1, 1, 2] = ((103, 41), (98, 39)) ∧
    applyDigits 946 30 [1, 1, 2] ⟨3, 29, 35⟩ = some ⟨21, 22, 22⟩ ∧
    applyDigits 946 30 [1, 19, 1, 1, 2] ⟨5, 26, 54⟩ = some ⟨21, 22, 22⟩ ∧
    reverseStep 473 946 30 ⟨21, 22, 22⟩ = .symmetry 22 22 22 11 := by
  decide +kernel

theorem rejectedWord77 :
    rows [1, 4, 12, 4, 1, 7] = ((2419, 310), (1943, 249)) ∧
    applyDigits 154 12 [1, 4, 12, 4, 1, 7] ⟨3, 10, 18⟩ = none := by
  decide +kernel

end Return.RouteCertificate
