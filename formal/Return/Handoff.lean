import Return.Walk

namespace Return.Handoff

inductive History where
  | n259 | n403
  deriving Repr, DecidableEq

def History.input : History → Nat
  | .n259 => 259
  | .n403 => 403

inductive Ordinal where
  | first | second
  deriving Repr, DecidableEq

def Ordinal.offset : Ordinal → Nat
  | .first => 0
  | .second => 1

structure Occurrence where
  square : Square
  hit : Symmetry
  deriving Repr, DecidableEq

/-- The driver selects by ordinal in the sequence of eligible forms. An
occurrence supplies a verdict only if its reverse walk actually finishes. -/
def occurrence? (h : History) (o : Ordinal) : Option Occurrence := do
  let e ← (eligibleSquares h.input)[o.offset]?
  let .returned hit := reverseSquare h.input e | none
  return ⟨e, hit⟩

def Agrees (h : History) (o : Ordinal) (answer : Query → Bool) : Prop :=
  match occurrence? h o with
  | some t => answer t.square.form.query = proper h.input t.hit.divisor
  | none => False

/-- The encoder gets the private prefix and commits once. Only the driver and
the specification see the ordinal. The decoder gets the message and (P,Q). -/
def Correct {M : Type u} (send : History → M) (decode : M → Query → Bool) : Prop :=
  ∀ h o, Agrees h o (decode (send h))

/-- On the two observed residues, false saves 1 and true saves 2. -/
def residueBit (f : Form) : Bool := f.p % 3 == 2

def sendBit (h : History) : Bool := residueBit (initial h.input)

def decodeBit (bit : Bool) (query : Query) : Bool :=
  query.1 % 3 != (if bit then 2 else 1)

/-- One bit suffices at F₁. Every correct deterministic scheme, of any
message type, attains two distinct messages already on these two prefixes. -/
theorem oneBitHandoff :
    Correct sendBit decodeBit ∧
    ∀ {M : Type u} (send : History → M) (decode : M → Query → Bool),
      Correct send decode → send .n259 ≠ send .n403 := by
  constructor
  · intro h o
    unfold Agrees
    rw [fourSquareReturns]
    cases h <;> cases o <;> decide +kernel
  · intro M send decode correct same
    have turn := correct .n259 .second
    have skip := correct .n403 .first
    simp only [Agrees, fourSquareReturns] at turn skip
    change decode (send .n259) (14, 9) = true at turn
    change decode (send .n403) (14, 9) = false at skip
    rw [same, skip] at turn
    contradiction
where
  /-- Each row gives the selected square (index, form, root) and the symmetry
  reached from it (checks, P, P′, Q, divisor). -/
  fourSquareReturns (h : History) (o : Ordinal) : occurrence? h o = some (match h, o with
    | .n259, .first  => ⟨⟨4, ⟨10, 13, 9⟩, 3⟩, ⟨1, 16, 16, 1, 1⟩⟩
    | .n259, .second => ⟨⟨6, ⟨7, 14, 9⟩, 3⟩, ⟨4, 14, 14, 7, 7⟩⟩
    | .n403, .first  => ⟨⟨4, ⟨23, 14, 9⟩, 3⟩, ⟨1, 20, 20, 1, 1⟩⟩
    | .n403, .second => ⟨⟨6, ⟨26, 13, 9⟩, 3⟩, ⟨4, 13, 13, 26, 13⟩⟩) := by
    cases h <;> cases o <;> decide +kernel

def ordinalDecoder (_ : Unit) (o : Ordinal) (_ : Query) : Bool :=
  o == .second

/-- Give the square ordinal to Dido. The first return is 1, and a fixed
message of type Unit now suffices to skip the first and turn on the second. -/
theorem ordinalNeedsNoHistory (h : History) :
    ((occurrence? h .first).map (·.hit.divisor)) = some 1 ∧
    ∀ o, Agrees h o (ordinalDecoder () o) := by
  constructor
  · rw [oneBitHandoff.fourSquareReturns.{0}]
    cases h <;> rfl
  · intro o
    unfold Agrees
    rw [oneBitHandoff.fourSquareReturns.{0}]
    cases h <;> cases o <;> decide +kernel

theorem fixedLengthPositive {width : Nat} (send : History → BitVec width)
    (decode : BitVec width → Query → Bool) (correct : Correct send decode) : 0 < width := by
  cases width with
  | zero => exact False.elim (oneBitHandoff.2 send decode correct (Subsingleton.elim _ _))
  | succ w => exact Nat.zero_lt_succ w

theorem initialForms :
    initial 259 = ⟨1, 16, 3⟩ ∧ initial 403 = ⟨1, 20, 3⟩ ∧
    sendBit .n259 = false ∧ sendBit .n403 = true := by
  decide +kernel

end Return.Handoff
