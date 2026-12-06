import Return.PrefixFamily

namespace Return.PrefixGame
open PrefixFamily

/-- A nonempty binary word with first digit one, represented by its length and value. -/
structure BinaryPrefix where
  length : Nat
  value : Nat
  nonempty : 0 < length
  leading : 2 ^ (length - 1) ≤ value
  fits : value < 2 ^ length

/-- Append exactly extra digits, allowing leading zeros in the suffix. -/
def BinaryPrefix.Contains (p : BinaryPrefix) (extra n : Nat) : Prop :=
  p.value * 2 ^ extra ≤ n ∧ n < (p.value + 1) * 2 ^ extra

theorem contains_iff_digits (p : BinaryPrefix) (extra n : Nat) :
    p.Contains extra n ↔ n / 2 ^ extra = p.value := by
  have pos := Nat.pow_pos (by decide : 0 < 2) (n := extra)
  constructor
  · rintro ⟨lo, hi⟩
    exact Nat.div_eq_of_lt_le lo hi
  · intro digits
    obtain ⟨lo, hi⟩ := (Nat.div_eq_iff pos).mp digits
    exact ⟨lo, by rw [Nat.add_mul, Nat.one_mul]; omega⟩

/-- Take the first point of 100 + 336k strictly above the square root of
the left endpoint. -/
def chooseK (p : BinaryPrefix) : Nat :=
  (((p.value * 2 ^ (p.length + 24)).sqrt - 100) / 336) + 1

theorem fillsCylinder (p : BinaryPrefix) (h : History) :
    p.Contains (p.length + 24) (input (chooseK p) h) := by
  let b := 2 ^ p.length
  let w := 2 ^ (p.length + 24)
  let left := p.value * w
  let x := left.sqrt
  have width : w = 16777216 * b := by
    dsimp only [w, b]; rw [Nat.pow_add, show 2 ^ 24 = 16777216 by decide]; exact Nat.mul_comm _ _
  have bPos : 0 < b := Nat.pow_pos (by decide)
  have wPos : 0 < w := by omega
  have aPos := Nat.le_trans (Nat.one_le_pow _ _ (by decide : 0 < 2)) p.leading
  have lowerX : 100 ≤ x := by
    apply le_sqrt_of_square_le
    have atLeast := Nat.mul_le_mul_right w aPos
    change 100 * 100 ≤ p.value * w
    omega
  -- The rightmost h-bit prefix still has left endpoint below (4096b)².
  have upperX : x < 4096 * b := by
    apply sqrt_lt_of_lt_square
    calc left < b * w := Nat.mul_lt_mul_of_pos_right p.fits wPos
         _ = (4096 * b) * (4096 * b) := by rw [width]; grind
  have grid : x < s (chooseK p) ∧ s (chooseK p) ≤ x + 336 := by
    change x < 4 * (25 + 84 * ((x - 100) / 336 + 1)) ∧
      4 * (25 + 84 * ((x - 100) / 336 + 1)) ≤ x + 336
    omega
  have pastLeft := Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt left) (Nat.mul_self_le_mul_self grid.1)
  -- The larger input exceeds the left endpoint by at most 673x + 113232.
  have ceiling := Nat.mul_self_le_mul_self grid.2
  rw [show (x + 336) * (x + 336) = x * x + 672 * x + 112896 by grind] at ceiling
  have floorSquare : x * x ≤ left := Nat.sqrt_le left
  have gap : 3 * g (chooseK p) h ≤ s (chooseK p) := by
    cases h <;> dsimp [s, g, u] <;> omega
  change left ≤ input (chooseK p) h ∧ input (chooseK p) h < (p.value + 1) * w
  rw [show (p.value + 1) * w = left + w by simp [left, Nat.add_mul]]
  unfold input
  omega

/-- Both legal completions give Dido the same prefix, square root, index,
ordinal and square. Even an encoder chosen for this particular prefix
must distinguish the two histories. -/
theorem prefixHandoff (p : BinaryPrefix) :
    ∃ k, (∀ h, p.Contains (p.length + 24) (input k h) ∧
          outcome? (input k h) = some (commonObservation k, h == .n₁)) ∧
      CorrectAt k (sendBit k) decodeBit ∧
      ∀ {M : Type v} (send : History → M) (decode : M → BinaryPrefix → Observation → Bool),
        CorrectAt k send (fun msg => decode msg p) → send .n₀ ≠ send .n₁ := by
  refine ⟨chooseK p, fun h => ⟨fillsCylinder p h, firstOutcome _ _⟩, oneBitHandoff.{0}.1 _, ?_⟩
  exact fun send decode => oneBitHandoff.2 _ send (fun msg => decode msg p)

/-- A completed input, with all its bits now fixed, can be the next prefix. -/
def BinaryPrefix.append (p : BinaryPrefix) (extra n : Nat) (within : p.Contains extra n) :
    BinaryPrefix where
  length := p.length + extra
  value := n
  nonempty := by have := p.nonempty; omega
  leading := by
    have lengthEq : p.length + extra - 1 = (p.length - 1) + extra := by have := p.nonempty; omega
    rw [lengthEq, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ p.leading) within.1
  fits := by
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le within.2 (Nat.mul_le_mul_right _ p.fits)

/-- A player can choose either verdict and hand back a longer legal prefix.
The theorem applies again after any further extension by the other player. -/
theorem nextMove (p : BinaryPrefix) (worth : Bool) :
    ∃ q : BinaryPrefix, q.length = p.length + (p.length + 24) ∧
      p.Contains (p.length + 24) q.value ∧ (outcome? q.value).map Prod.snd = some worth := by
  let h : History := if worth then .n₁ else .n₀
  have within := fillsCylinder p h
  refine ⟨p.append _ _ within, rfl, within, ?_⟩
  change (outcome? (input (chooseK p) h)).map Prod.snd = some worth
  rw [firstOutcome]
  cases worth <;> rfl

end Return.PrefixGame
