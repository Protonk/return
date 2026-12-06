import Std

/-! Multiplier-one SQUFOF, with the form index starting at one. -/
namespace Return

structure Form where
  prevQ : Nat
  p : Nat
  q : Nat
  deriving Repr, DecidableEq

abbrev Query := Nat × Nat

def Form.query (f : Form) : Query := (f.p, f.q)

def radicand (n : Nat) : Nat := if n % 4 = 1 then 2 * n else n

def initial (n : Nat) : Form :=
  let d := radicand n
  let s := d.sqrt
  ⟨1, s, d - s * s⟩

def cutoff (d : Nat) : Nat := (64 * d).sqrt.sqrt

/-- The subtraction in the update of Q takes place in ℤ. Convert back to an
unsigned register only after adding the entire correction to the old Q̂. -/
def advance (s : Nat) (f : Form) : Form :=
  let b := (s + f.p) / f.q
  let nextP := b * f.q - f.p
  let nextQ := (f.prevQ : Int) + (b : Int) * ((f.p : Int) - (nextP : Int))
  ⟨f.q, nextP, nextQ.toNat⟩

structure Visit where
  index : Nat
  form : Form
  deriving Repr, DecidableEq

private def walk (s : Nat) : Nat → Nat → Form → List Visit
  | 0, _, _ => []
  | fuel + 1, index, f =>
    ⟨index, f⟩ :: (if index % 2 = 0 ∧ f.q = 1 then []
                   else walk s fuel (index + 1) (advance s f))

/-- Include F₁ and at most F_(B+2), including an earlier period square. -/
def forward (n : Nat) : List Visit :=
  let d := radicand n
  walk d.sqrt (2 * cutoff d + 2) 1 (initial n)

structure Square where
  index : Nat
  form : Form
  root : Nat
  deriving Repr, DecidableEq

def Visit.square? (v : Visit) : Option Square := do
  guard (v.index % 2 == 0)
  let r := v.form.q.sqrt
  guard (r != 0 && r * r == v.form.q)
  return ⟨v.index, v.form, r⟩

def eligibleSquares (n : Nat) : List Square := (forward n).filterMap Visit.square?

def key (q : Nat) : Nat := if q % 2 = 0 then q / 2 else q

/-- Recover Q from P² + Q̂ Q = D, checking positivity and exact division. -/
private def completeForm? (d prevQ p : Nat) : Option Form := do
  guard (prevQ != 0 && p * p < d)
  let remainder := d - p * p
  guard (remainder % prevQ == 0)
  return ⟨prevQ, p, remainder / prevQ⟩

def inverseRoot? (n : Nat) (e : Square) : Option Form := do
  let d := radicand n
  let s := d.sqrt
  let f := e.form
  guard (e.index % 2 == 0 && e.root != 0 && e.root * e.root == f.q)
  guard (f.p ≤ s && f.p * f.p + f.prevQ * f.q == d)
  completeForm? d e.root (s - (s - f.p) % e.root)

structure Symmetry where
  checks : Nat
  p : Nat
  nextP : Nat
  q : Nat
  divisor : Nat
  deriving Repr, DecidableEq

inductive Reversal where
  | returned (hit : Symmetry)
  | exhausted
  | invalid
  deriving Repr, DecidableEq

private def reverseChecks (n d s : Nat) : Nat → Nat → Form → Reversal
  | 0, _, _ => .exhausted
  | fuel + 1, done, f =>
    let nextP := ((s + f.p) / f.q) * f.q - f.p
    if nextP = f.p then
      let divisor := key f.q
      if divisor != 0 && n % divisor == 0 then
        .returned ⟨done + 1, f.p, nextP, f.q, divisor⟩
      else .invalid
    else
      match completeForm? d f.q nextP with
      | some next => reverseChecks n d s fuel (done + 1) next
      | none => .invalid

/-- Each unit of fuel permits one equality check, including the successful one.
The finite investigations below use 64 checks per reversal. -/
def reverseSquare (n : Nat) (e : Square) (fuel : Nat := 64) : Reversal :=
  match inverseRoot? n e with
  | none => .invalid
  | some start => reverseChecks n (radicand n) (radicand n).sqrt fuel 0 start

def proper (n divisor : Nat) : Bool :=
  1 < divisor && divisor < n && n % divisor == 0

theorem Visit.square?_spec {v : Visit} {e : Square} (tested : v.square? = some e) :
    e.form = v.form ∧ e.form.q = e.root * e.root := by
  simp [Visit.square?, guard] at tested
  split at tested <;> simp [failure] at tested
  split at tested <;> simp at tested
  rename_i square
  subst e
  exact ⟨rfl, square.2.symm⟩

theorem forward_induction {n : Nat} {P : Form → Prop} (start : P (initial n))
    (step : ∀ f, P f → P (advance (radicand n).sqrt f)) : ∀ v ∈ forward n, P v.form := by
  exact scan _ _ _ start
where
  scan (fuel i : Nat) (f : Form) (hf : P f) :
      ∀ v ∈ walk (radicand n).sqrt fuel i f, P v.form := by
    induction fuel generalizing i f with
    | zero => simp [walk]
    | succ k ih =>
      intro v member
      simp only [walk, List.mem_cons] at member
      rcases member with rfl | later
      · exact hf
      · split at later
        · contradiction
        · exact ih _ _ (step f hf) _ later

end Return
