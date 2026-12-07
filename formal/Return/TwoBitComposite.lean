import Return.TwoBit
import Return.Advice

namespace Return.TwoBit

/-- The driver can select either public query on the ordinary exact walk
through its first stop. This test uses only the outward occurrences. -/
def supportsBoth (n : Nat) : Bool :=
  (firstQuery? n .p127).isSome && (firstQuery? n .p73).isSome

/-- At (73,225), a is the preceding coefficient and D = 73² + 225a. -/
private def candidateInput (a : Nat) := Serial.inputOfD (73*73 + a*225)

private def eligibleCandidate (a : Nat) : Bool :=
  let n := candidateInput a
  n % 2 == 1 && radicand n == 73*73 + a*225 && supportsBoth n

private theorem candidateBound (s a : Nat) (prev : a ≤ s + 73)
    (lower : s*s < 73*73 + a*225) : a ≤ 370 := by
  have small : s < 298 := by
    apply Nat.lt_of_not_ge
    intro large
    have prod := Nat.mul_le_mul_right (s + 73) large
    rw [Nat.mul_add, Nat.mul_add] at prod
    omega
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem candidateList :
    ((List.range 371).filter eligibleCandidate).map (fun a => (a, candidateInput a)) =
      [(97, 13577), (142, 37279), (158, 40879), (281, 34277)] := by decide +kernel

/-- Classify odd inputs by the occurrence of both queries, before reversing either square. -/
theorem inputsWithBoth {n : Nat} (odd : n % 2 = 1) :
    supportsBoth n = true ↔ n ∈ [13577, 34277, 37279, 40879] := by
  constructor
  · intro both
    obtain ⟨snap, found⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp both).2
    have query : snap.square.form.query = (73, 225) := by
      exact beq_iff_eq.mp (List.find?_some (p := fun s : Snapshot => s.square.form.query == Choice.p73.query) found)
    have seen : snap ∈ exactPrefix n := List.mem_of_find?_eq_some found
    obtain ⟨⟨v, hv, square⟩, _⟩ := snapshotSources (exactPrefix_subset n seen)
    rw [(Visit.square?_spec square).1] at query
    have hp : v.form.p = 73 := congrArg Prod.fst query
    have hq : v.form.q = 225 := congrArg Prod.snd query
    let a := v.form.prevQ
    have inv : 73*73 + a*225 = radicand n := by
      simpa [Form.Invariant, hp, hq, a] using forwardInvariant odd v hv
    have prev := forwardPrevQBound odd hv
    rw [hp] at prev
    have bound := candidateBound (radicand n).sqrt a prev (by rw [inv]; exact radicandGap odd)
    have original : candidateInput a = n := by
      rw [candidateInput, inv, Serial.inputOfRadicand odd]
    have eligible : eligibleCandidate a = true := by simp [eligibleCandidate, original, odd, both, inv]
    have member : (a, candidateInput a) ∈
        ((List.range 371).filter eligibleCandidate).map (fun x => (x, candidateInput x)) :=
      List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), eligible⟩, rfl⟩
    rw [candidateList, original] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member ⊢
    omega
  · intro member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Each cell gives the first matching form index and the divisor from its checked reversal. -/
theorem fourDivisorRows :
    let cell := fun n c => (occurrenceOn? n c).map (fun o => (o.square.index, o.hit.divisor))
    [13577, 34277, 37279, 40879].map (fun n => (cell n .p127, cell n .p73)) =
      [(some (38, 1), some (74, 1)), (some (22, 1), some (42, 151)),
       (some (70, 11), some (6, 1)), (some (20, 1), some (70, 1))] := by decide +kernel

/-- The fourth input collides with an original message on a query with opposite verdicts. -/
theorem lowBitsCollision :
    (initial 13577).q = 258 ∧ (initial 37279).q = 30 ∧
    BitVec.ofNat 2 (initial 13577).q = sendBits .n37279 ∧
    (occurrenceOn? 13577 .p127).map (fun o => proper 13577 o.hit.divisor) = some false ∧
    verdict? .n37279 .p127 = some true := by decide +kernel

/-- In a nontrivial factorization one of the two factors is at most the integer square root. -/
private theorem primeOfSmallTests {n : Nat} (big : 1 < n)
    (tested : ∀ k : Fin (n.sqrt+1), 1 < k.val → ¬ k.val ∣ n) : PrimeKey.IsPrime n := by
  refine ⟨big, fun a ⟨b, eq⟩ => ?_⟩
  by_cases one : a = 1
  · exact .inl one
  by_cases full : a = n
  · exact .inr full
  exfalso
  have adiv : a ∣ n := ⟨b, eq⟩
  have bdiv : b ∣ n := ⟨a, by rw [eq, Nat.mul_comm]⟩
  have apos := Nat.pos_of_dvd_of_pos adiv (by omega)
  have bpos := Nat.pos_of_dvd_of_pos bdiv (by omega)
  have bbig : 1 < b := by
    apply Nat.lt_of_not_ge
    intro small
    have : b = 1 := by omega
    simp [this] at eq
    omega
  by_cases sa : a ≤ n.sqrt
  · exact tested ⟨a, by omega⟩ (by change 1 < a; omega) adiv
  by_cases sb : b ≤ n.sqrt
  · exact tested ⟨b, by omega⟩ bbig bdiv
  have bound := Nat.mul_le_mul (show n.sqrt+1 ≤ a by omega) (show n.sqrt+1 ≤ b by omega)
  have gap : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  omega

theorem primeRows : PrimeKey.IsPrime 13577 ∧ PrimeKey.IsPrime 40879 := by
  constructor <;> apply primeOfSmallTests (by decide) <;> decide +kernel

def CompositeInput (n : Nat) : Prop := n % 2 = 1 ∧ supportsBoth n = true ∧ ∃ d, proper n d = true

theorem compositeInputs (n : Nat) : CompositeInput n ↔ n = 34277 ∨ n = 37279 := by
  constructor
  · rintro ⟨odd, both, d, good⟩
    have nonprime : ¬ PrimeKey.IsPrime n := by
      simp [proper] at good
      intro prime
      rcases prime.2 d (Nat.dvd_of_mod_eq_zero good.2) with one | whole <;> omega
    have inputs := (inputsWithBoth odd).mp both
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inputs
    rcases inputs with rfl | rfl | rfl | rfl
    · exact False.elim (nonprime primeRows.1)
    · exact .inl rfl
    · exact .inr rfl
    · exact False.elim (nonprime primeRows.2)
  · rintro (rfl | rfl)
    · exact ⟨by decide, by decide +kernel, 151, by decide⟩
    · exact ⟨by decide, by decide +kernel, 11, by decide⟩

def CompositeCorrect {M : Type u} (send : Nat → M) (decode : M → Query → Bool) : Prop :=
  ∀ n, CompositeInput n → ∀ c : Choice,
    (occurrenceOn? n c).map (fun o => proper n o.hit.divisor) = some (decode (send n) c.query)

def openingParity (n : Nat) : Bool := (initial n).q % 2 == 1

def decodeParity (oddOpening : Bool) (q : Query) : Bool :=
  q == (if oddOpening then Choice.p73.query else Choice.p127.query)

/-- The parity bit read at F₁ suffices on the entire promised domain.
The driver can separate the two composites at (127,225) after the message is fixed. -/
theorem compositeOneBitHandoff :
    CompositeCorrect openingParity decodeParity ∧
    ∀ {M : Type u} (send : Nat → M) (decode : M → Query → Bool),
      CompositeCorrect send decode → send 34277 ≠ send 37279 := by
  constructor
  · intro n legal c
    rcases (compositeInputs n).mp legal with rfl | rfl <;> cases c <;> decide +kernel
  · intro M send decode correct same
    have left := correct 34277 ((compositeInputs _).mpr (.inl rfl)) .p127
    have right := correct 37279 ((compositeInputs _).mpr (.inr rfl)) .p127
    rw [same] at left
    exact (by decide +kernel : verdict? .n34277 .p127 ≠ verdict? .n37279 .p127) (left.trans right.symm)

end Return.TwoBit
