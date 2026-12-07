import Return.Handoff
import Return.Records

namespace Return

namespace TwoBit

inductive History where
  | n34277 | n37279 | n40879
  deriving Repr, DecidableEq

def History.input : History → Nat
  | .n34277 => 34277
  | .n37279 => 37279
  | .n40879 => 40879

inductive Choice where
  | p127 | p73
  deriving Repr, DecidableEq

def Choice.query : Choice → Query
  | .p127 => (127, 225)
  | .p73 => (73, 225)

/-- First matching snapshot on the ordinary exact walk, including its first stop. -/
def firstQuery? (n : Nat) (c : Choice) : Option Snapshot :=
  (exactPrefix n).find? (fun s => s.square.form.query == c.query)

def occurrenceOn? (n : Nat) (c : Choice) : Option Handoff.Occurrence := do
  let s ← firstQuery? n c
  let .returned hit := reverseSquare n s.square | none
  return ⟨s.square, hit⟩

def occurrence? (h : History) (c : Choice) : Option Handoff.Occurrence := occurrenceOn? h.input c

theorem sixReturns (h : History) (c : Choice) : occurrence? h c = some (match h, c with
    | .n34277, .p127 => ⟨⟨22, ⟨233, 127, 225⟩, 15⟩, ⟨11, 261, 261, 1, 1⟩⟩
    | .n34277, .p73  => ⟨⟨42, ⟨281, 73, 225⟩, 15⟩, ⟨26, 151, 151, 151, 151⟩⟩
    | .n37279, .p127 => ⟨⟨70, ⟨94, 127, 225⟩, 15⟩, ⟨40, 187, 187, 22, 11⟩⟩
    | .n37279, .p73  => ⟨⟨6, ⟨142, 73, 225⟩, 15⟩, ⟨1, 193, 193, 2, 1⟩⟩
    | .n40879, .p127 => ⟨⟨20, ⟨110, 127, 225⟩, 15⟩, ⟨9, 201, 201, 2, 1⟩⟩
    | .n40879, .p73  => ⟨⟨70, ⟨158, 73, 225⟩, 15⟩, ⟨33, 201, 201, 2, 1⟩⟩) := by
  cases h <;> cases c <;> decide +kernel

def verdict? (h : History) (c : Choice) : Option Bool :=
  (occurrence? h c).map (fun o => proper h.input o.hit.divisor)

def Correct {M : Type u} (send : History → M) (decode : M → Query → Bool) : Prop :=
  ∀ h c, verdict? h c = some (decode (send h) c.query)

def sendBits (h : History) : BitVec 2 := BitVec.ofNat 2 (initial h.input).q

def decodeBits (b : BitVec 2) (q : Query) : Bool :=
  (b == 1 && q == (73, 225)) || (b == 2 && q == (127, 225))

theorem openingCoefficients :
    (initial 34277).q = 433 ∧ (initial 37279).q = 30 ∧ (initial 40879).q = 75 ∧
    sendBits .n34277 = 1 ∧ sendBits .n37279 = 2 ∧ sendBits .n40879 = 3 := by decide +kernel

theorem attainableMessages (m : BitVec 2) :
    (∃ h, sendBits h = m) ↔ m ∈ [1, 2, 3] := by
  obtain ⟨_, _, _, a, b, c⟩ := openingCoefficients
  constructor
  · rintro ⟨h, rfl⟩
    cases h <;> simp [a, b, c]
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro (rfl | rfl | rfl)
    · exact ⟨.n34277, a⟩
    · exact ⟨.n37279, b⟩
    · exact ⟨.n40879, c⟩

/-- The low two bits of Q₁ work. Every correct sender is injective on the
three histories, with a single message committed before either choice. -/
theorem twoBitHandoff :
    Correct sendBits decodeBits ∧
    ∀ {M : Type u} (send : History → M) (decode : M → Query → Bool),
      Correct send decode → ∀ a b, send a = send b → a = b := by
  constructor
  · intro h c
    rw [verdict?, sixReturns]
    cases h <;> cases c <;> decide +kernel
  · intro M send decode correct a b same
    have agree (c : Choice) : verdict? a c = verdict? b c := by
      rw [correct, correct, same]
    have left := agree .p127
    have right := agree .p73
    cases a <;> cases b <;> first | rfl | simp [verdict?, sixReturns, proper, History.input] at left right

theorem fixedLengthAtLeastTwo {w : Nat} (send : History → BitVec w)
    (decode : BitVec w → Query → Bool) (correct : Correct send decode) : 2 ≤ w := by
  have distinct (a b : History) (hne : a ≠ b) : (send a).toNat ≠ (send b).toNat :=
    fun eq => hne (twoBitHandoff.2 send decode correct a b (BitVec.eq_of_toNat_eq eq))
  have ab := distinct .n34277 .n37279 (by decide)
  have ac := distinct .n34277 .n40879 (by decide)
  have bc := distinct .n37279 .n40879 (by decide)
  have ha := (send .n34277).isLt
  have hb := (send .n37279).isLt
  have hc := (send .n40879).isLt
  have enough : 2 < 2^w := by omega
  cases w with
  | zero => contradiction
  | succ w => cases w <;> simp_all

end TwoBit
end Return
