import Return.ImmediateReturn
import Return.ForwardInvariant

namespace Return.PrefixFamily

inductive History where
  | n₀ | n₁
  deriving DecidableEq, Repr

def u (k : Nat) := 25 + 84 * k
def s (k : Nat) := 4 * u k

/-- The gap above s² is 3g in both histories. -/
def g (k : Nat) : History → Nat
  | .n₀ => 1
  | .n₁ => u k

def input (k : Nat) (h : History) := s k * s k + 3 * g k h

private theorem gapBounds (k : Nat) (h : History) :
    0 < g k h ∧ g k h ≤ u k ∧ g k h % 4 = 1 := by
  cases h <;> simp [g, u] <;> omega

theorem inputModFour (k : Nat) (h : History) : input k h % 4 = 3 := by
  have hs : s k % 4 = 0 := by simp [s]
  have hg := (gapBounds k h).2.2
  simp only [input, Nat.add_mod, Nat.mul_mod (s k) (s k), hs, Nat.zero_mul, Nat.zero_mod,
    Nat.zero_add, Nat.mod_mod]
  omega

theorem radicand_eq (k : Nat) (h : History) : radicand (input k h) = input k h := by
  simp [radicand, inputModFour]

theorem sqrt_lt_of_lt_square {n b : Nat} (lt : n < b * b) : n.sqrt < b :=
  Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt (Nat.sqrt_le n) lt)

theorem le_sqrt_of_square_le {n b : Nat} (le : b * b ≤ n) : b ≤ n.sqrt := by
  have := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt le (Nat.lt_succ_sqrt n))
  omega

private theorem betweenSquares (k : Nat) (h : History) :
    s k * s k < input k h ∧ input k h < (s k + 1) * (s k + 1) := by
  have := gapBounds k h
  simp only [input, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have : s k = 4 * u k := rfl
  omega

theorem inputSqrt (k : Nat) (h : History) : (input k h).sqrt = s k := by
  obtain ⟨lo, hi⟩ := betweenSquares k h
  have := le_sqrt_of_square_le (Nat.le_of_lt lo)
  have := sqrt_lt_of_lt_square hi
  omega

theorem sevenDivides (k : Nat) : 7 ∣ input k .n₀ := by
  apply Nat.dvd_of_mod_eq_zero
  have rem : s k % 7 = 2 := by dsimp [s, u]; omega
  simp [input, g, Nat.add_mod, Nat.mul_mod (s k), rem]

theorem oddComposites (k : Nat) :
    input k .n₀ % 2 = 1 ∧ input k .n₁ % 2 = 1 ∧
    proper (input k .n₀) 7 = true ∧
    input k .n₁ = u k * (16 * u k + 3) ∧ proper (input k .n₁) (u k) = true := by
  have a := inputModFour k .n₀
  have b := inputModFour k .n₁
  have size : 25 ≤ u k := by simp [u]
  have square : 100 * 100 ≤ s k * s k := Nat.mul_self_le_mul_self (by dsimp [s]; omega)
  have seven := Nat.mod_eq_zero_of_dvd (sevenDivides k)
  have factor : input k .n₁ = u k * (16 * u k + 3) := by unfold input s g; grind
  have divides : u k ∣ input k .n₁ := ⟨_, factor⟩
  refine ⟨by omega, by omega, ?_, factor, ?_⟩
  · simp [proper, seven, show 7 < input k .n₀ by dsimp [input]; omega]
  · have big : u k < input k .n₁ := by dsimp [input, g]; omega
    simp [proper, big, Nat.mod_eq_zero_of_dvd divides, show 1 < u k by omega]

/-- The cutoff admits the opening 3 and is below 2u even on the larger input. -/
private theorem cutoffBounds (k : Nat) (h : History) : 7 ≤ cutoff (input k h) ∧
    cutoff (input k h) < 2 * u k := by
  have size : 25 ≤ u k := by simp [u]
  have low : 100 * 100 ≤ s k * s k := Nat.mul_self_le_mul_self (by dsimp [s]; omega)
  obtain ⟨lo, hi⟩ := betweenSquares k h
  constructor
  · apply le_sqrt_of_square_le
    apply le_sqrt_of_square_le
    omega
  · have bound : 64 * input k h < (8 * (s k + 1)) * (8 * (s k + 1)) := by
      have := Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < 64)
      grind
    have mid := sqrt_lt_of_lt_square bound
    apply sqrt_lt_of_lt_square
    have big := Nat.mul_le_mul_left (2 * u k) (show 50 ≤ 2 * u k by omega)
    dsimp [s] at mid
    omega

private def t (k : Nat) := (s k - 1) / 3

def first (k : Nat) (h : History) : Form := ⟨1, s k, 3 * g k h⟩

def second (k : Nat) : History → Form
  | .n₀ => ⟨3, s k - 2, 4 * t k + 1⟩
  | .n₁ => ⟨3 * u k, 2 * u k, 4 * u k + 1⟩

def third (k : Nat) : History → Form
  | .n₀ => ⟨4 * t k + 1, t k + 2, 2 * t k⟩
  | .n₁ => ⟨4 * u k + 1, 2 * u k + 1, 3 * u k - 1⟩

def fourth (k : Nat) (h : History) : Square :=
  ⟨4, ⟨(third k h).q, s k - 3, 9⟩, 3⟩

theorem opening (k : Nat) (h : History) : initial (input k h) = first k h := by
  simp only [initial, radicand_eq, inputSqrt, first]
  simp [input]

private theorem advanceWith {s b p q : Nat} {f : Form}
    (quot : (s + f.p) / f.q = b) (middle : b * f.q - f.p = p)
    (last : (f.prevQ : Int) + (b : Int) * ((f.p : Int) - (p : Int)) = (q : Int)) :
    advance s f = ⟨f.q, p, q⟩ := by simp [advance, quot, middle, last]

private theorem threeSteps (k : Nat) (h : History) :
    advance (s k) (first k h) = second k h ∧
    advance (s k) (second k h) = third k h ∧
    advance (s k) (third k h) = (fourth k h).form := by
  have scale : s k = 3 * t k + 1 := by dsimp [t, s, u]; omega
  have ht : 33 ≤ t k := by dsimp [t, s, u]; omega
  have hu : 25 ≤ u k := by simp [u]
  cases h with
  | n₀ =>
    dsimp [first, second, third, fourth, g]
    refine ⟨advanceWith (b := 2 * t k) ?_ ?_ ?_, advanceWith (b := 1) ?_ ?_ ?_,
      advanceWith (b := 2) ?_ ?_ ?_⟩ <;> dsimp only
    · omega
    · omega
    · have diff : (s k : Int) - ((s k - 2 : Nat) : Int) = 2 := by omega
      simp [diff]; omega
    · apply Nat.div_eq_of_lt_le <;> omega
    · omega
    · omega
    · apply Nat.div_eq_of_lt_le <;> omega
    · omega
    · omega
  | n₁ =>
    dsimp [first, second, third, fourth, g, s]
    refine ⟨advanceWith (b := 2) ?_ ?_ ?_, advanceWith (b := 1) ?_ ?_ ?_,
      advanceWith (b := 2) ?_ ?_ ?_⟩ <;> dsimp only <;>
      first | (apply Nat.div_eq_of_lt_le <;> omega) | omega

theorem firstFour (k : Nat) (h : History) : ∃ tail, forward (input k h) =
    ⟨1, first k h⟩ :: ⟨2, second k h⟩ :: ⟨3, third k h⟩ :: ⟨4, (fourth k h).form⟩ :: tail := by
  obtain ⟨ab, bc, cd⟩ := threeSteps k h
  have cut := (cutoffBounds k h).1
  apply forwardFirstFour _ (opening k h)
  · simpa [radicand_eq, inputSqrt] using ab
  · simpa [radicand_eq, inputSqrt] using bc
  · simpa [radicand_eq, inputSqrt] using cd
  · cases h <;> dsimp [second, t, s, u] <;> omega
  · rw [radicand_eq]; omega

theorem secondCoefficients (k : Nat) :
    (second k .n₀).q = (4 * s k - 1) / 3 ∧ (second k .n₁).q = 4 * u k + 1 ∧
    ∀ h, (second k h).q % 8 = 5 := by
  refine ⟨?_, rfl, ?_⟩
  · dsimp [second, t, s, u]; omega
  · intro h; cases h <;> dsimp [second, t, s, u] <;> omega

private theorem squareModEight (x : Nat) : x * x % 8 ≠ 5 := by
  rw [Nat.mul_mod]
  have cases : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem squareTests (k : Nat) (h : History) :
    (Visit.mk 1 (first k h)).square? = none ∧ (Visit.mk 2 (second k h)).square? = none ∧
    (Visit.mk 3 (third k h)).square? = none ∧
    (Visit.mk 4 (fourth k h).form).square? = some (fourth k h) := by
  have nine : (9 : Nat).sqrt = 3 := by decide +kernel
  refine ⟨by simp [Visit.square?, guard, failure], ?_, by simp [Visit.square?, guard, failure],
    by simp [Visit.square?, fourth, guard, nine]⟩
  have miss : (second k h).q.sqrt * (second k h).q.sqrt ≠ (second k h).q := by
    intro square
    exact squareModEight _ ((congrArg (· % 8) square).trans ((secondCoefficients k).2.2 h))
  simp [Visit.square?, guard, miss, failure]

theorem firstEligible (k : Nat) (h : History) :
    (eligibleSquares (input k h)).head? = some (fourth k h) := by
  obtain ⟨tail, path⟩ := firstFour k h
  obtain ⟨a, b, c, d⟩ := squareTests k h
  simp [eligibleSquares, path, a, b, c, d]

def liveRecords : History → Records
  | .n₀ => ⟨[(3, 1)], [3]⟩
  | .n₁ => ⟨[], []⟩

private theorem departAbove (records : Records) {limit : Nat} {f : Form} (large : limit < f.q) :
    records.depart limit .literal f = records := by
  have queue : ¬ 2 * key f.q ≤ limit := by unfold key; split <;> omega
  have list : ¬ (if f.q % 2 = 0 then f.q else 2 * f.q) < limit := by split <;> omega
  simp [Records.depart, queueEntry?, ListRule.coefficient?, queue, list]

private theorem recordsAtFour (k : Nat) (h : History) :
    let limit := cutoff (input k h)
    let a := (⟨[], []⟩ : Records).depart limit .literal (first k h)
    (a.depart limit .literal (second k h)).depart limit .literal (third k h) = liveRecords h := by
  dsimp only
  obtain ⟨lo, hi⟩ := cutoffBounds k h
  have large₂ : cutoff (input k h) < (second k h).q := by
    cases h <;> dsimp [second, t, s, u] at * <;> omega
  have large₃ : cutoff (input k h) < (third k h).q := by
    cases h <;> dsimp [third, t, s, u] at * <;> omega
  rw [departAbove _ large₃, departAbove _ large₂]
  cases h with
  | n₀ =>
    have rem : s k % 3 = 1 := by dsimp [s, u]; omega
    simp [first, g, Records.depart, queueEntry?, ListRule.coefficient?, key, liveRecords, rem,
      show 6 ≤ cutoff (input k .n₀) by omega, show 6 < cutoff (input k .n₀) by omega]
  | n₁ =>
    apply departAbove
    change cutoff (input k .n₁) < 3 * u k
    omega

/-- Arrival at the first queried square, before the exact policy acts. -/
theorem firstExactSquare (k : Nat) (h : History) :
    (exactPrefix (input k h)).head? = some ⟨fourth k h, 1, liveRecords h⟩ := by
  obtain ⟨tail, path⟩ := firstFour k h
  obtain ⟨a, b, c, d⟩ := squareTests k h
  simp only [exactPrefix, snapshots, path, collectSnapshots, radicand_eq, a, b, c, d,
    exactPrefix.throughStop, List.head?_cons, recordsAtFour]

theorem squareReturn (k : Nat) (h : History) :
    inverseRoot? (input k h) (fourth k h) = some ⟨3, s k, g k h⟩ ∧
    reverseSquare (input k h) (fourth k h) = .returned ⟨1, s k, s k, g k h, g k h⟩ := by
  obtain ⟨tail, path⟩ := firstFour k h
  have odd := inputModFour k h
  have valid := forwardInvariant (by omega : input k h % 2 = 1) ⟨4, (fourth k h).form⟩
    (by rw [path]; simp)
  have root : (radicand (input k h)).sqrt = s k := by rw [radicand_eq, inputSqrt]
  have size : 100 ≤ s k := by dsimp [s, u]; omega
  have gap := gapBounds k h
  have normalized : key (g k h) = g k h := by unfold key; split <;> omega
  have divides : g k h ∣ 2 * s k := by
    cases h with
    | n₀ => exact Nat.one_dvd _
    | n₁ => exact ⟨8, by dsimp [s, g]; omega⟩
  obtain ⟨start, _, hit⟩ := immediateReturn (e := fourth k h) root
    (by change 4 % 2 = 0; decide) (by change 0 < 3; decide) (by rfl)
    valid (Nat.sub_le _ _) (by change (s k - 3) % 3 = s k % 3; omega)
    (show (radicand (input k h) - s k * s k) / 3 = g k h by rw [radicand_eq]; simp [input])
    gap.1 divides
  exact ⟨start, by simpa only [normalized] using hit 63⟩

theorem publicInputGcd (k : Nat) (h : History) : (s k).gcd (input k h) = g k h := by
  simp only [input, Nat.gcd_mul_left_add_right]
  cases h with
  | n₀ =>
    change (s k).gcd 3 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec 3, show s k % 3 = 1 by dsimp [s, u]; omega]
    decide
  | n₁ =>
    change (4 * u k).gcd (3 * u k) = u k
    rw [Nat.gcd_mul_right]
    exact Nat.one_mul _

theorem ordinaryQueueKeys (k : Nat) (h : History) :
    (exactPrefix (input k h)).head?.map (fun snap => snap.records.queue.map Prod.fst) =
      some (match h with | .n₀ => [3] | .n₁ => []) := by
  rw [firstExactSquare]
  cases h <;> rfl

structure Observation where
  sqrt : Nat
  index : Nat
  ordinal : Nat
  query : Query
  deriving Repr, DecidableEq

/-- Read both clocks and the public coefficients on an actual exact-walk
arrival. The verdict requires a completed, checked reversal. -/
def outcome? (n : Nat) : Option (Observation × Bool) := do
  let snap ← (exactPrefix n).head?
  let .returned hit := reverseSquare n snap.square | none
  return (⟨(radicand n).sqrt, snap.square.index, snap.ordinal, snap.square.form.query⟩,
    proper n hit.divisor)

def commonObservation (k : Nat) : Observation := ⟨s k, 4, 1, (s k - 3, 9)⟩

theorem firstOutcome (k : Nat) (h : History) :
    outcome? (input k h) = some (commonObservation k, h == .n₁) := by
  have worth : proper (input k h) (g k h) = (h == .n₁) := by
    cases h with
    | n₀ => rfl
    | n₁ => exact (oddComposites k).2.2.2.2
  simp [outcome?, firstExactSquare, (squareReturn k h).2, radicand_eq, inputSqrt, worth]
  rfl

/-- Revealing N gives a decoder with the actual divisor available by gcd. -/
theorem publicInputControl (k : Nat) (h : History) :
    (outcome? (input k h)).map Prod.snd = some (proper (input k h) ((s k).gcd (input k h))) := by
  rw [firstOutcome, publicInputGcd]
  cases h with
  | n₀ => rfl
  | n₁ => exact congrArg some (oddComposites k).2.2.2.2.symm

def sendBit (k : Nat) (h : History) : Bool := (initial (input k h)).q == 3

def decodeBit (bit : Bool) (_ : Observation) : Bool := !bit

def CorrectAt {M : Type v} (k : Nat) (send : History → M) (decode : M → Observation → Bool) : Prop :=
  ∀ h, match outcome? (input k h) with
    | some (obs, worth) => decode (send h) obs = worth
    | none => False

/-- Uniform upper bound from Q₁, with an arbitrary deterministic encoder
and decoder in the lower bound at each k. -/
theorem oneBitHandoff :
    (∀ k, CorrectAt k (sendBit k) decodeBit) ∧
    ∀ k {M : Type v} (send : History → M) (decode : M → Observation → Bool),
      CorrectAt k send decode → send .n₀ ≠ send .n₁ := by
  constructor
  · intro k h
    rw [firstOutcome]
    cases h <;> simp [sendBit, opening, first, g, u, decodeBit] <;> omega
  · intro k M send decode correct same
    have skip := correct .n₀
    have turn := correct .n₁
    rw [firstOutcome] at skip turn
    rw [same] at skip
    exact Bool.noConfusion (turn.symm.trans skip)

theorem fixedLengthPositive {k width : Nat} (send : History → BitVec width)
    (decode : BitVec width → Observation → Bool) (correct : CorrectAt k send decode) : 0 < width := by
  cases width with
  | zero => exact False.elim (oneBitHandoff.2 k send decode correct (Subsingleton.elim _ _))
  | succ _ => exact Nat.zero_lt_succ _

end Return.PrefixFamily
