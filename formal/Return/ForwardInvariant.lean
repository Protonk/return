import Return.PrimeKey

namespace Return

theorem squareModFour (x : Nat) : x * x % 4 = 0 ∨ x * x % 4 = 1 := by
  rw [Nat.mul_mod]
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem radicandModFour {n : Nat} (odd : n % 2 = 1) :
    radicand n % 4 = 2 ∨ radicand n % 4 = 3 := by unfold radicand; split <;> omega

private structure Reduced (d : Nat) (f : Form) : Prop where
  invariant : f.Invariant d
  p_le : f.p ≤ d.sqrt
  positive : 0 < f.q
  q_le : f.q ≤ d.sqrt + f.p
  prevQ_le : f.prevQ ≤ d.sqrt + f.p

private theorem reducedInitial {n : Nat} (lower : (radicand n).sqrt * (radicand n).sqrt < radicand n) :
    Reduced (radicand n) (initial n) := by
  let d := radicand n
  let s := d.sqrt
  change s * s < d at lower
  have upper : d < (s + 1) * (s + 1) := Nat.lt_succ_sqrt d
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at upper
  change Reduced d ⟨1, s, d - s * s⟩
  constructor
  · change s * s + 1 * (d - s * s) = d
    omega
  · exact Nat.le_refl _
  · change 0 < d - s * s
    omega
  · change d - s * s ≤ s + s
    omega
  · change 1 ≤ s + s
    omega

private theorem stepIdentity (a p q b x : Int) (middle : x = b * q - p) :
    x * x + q * (a + b * (p - x)) = p * p + a * q := by subst x; grind

private theorem reducedAdvance {d : Nat} {f : Form} (h : Reduced d f) (lower : d.sqrt * d.sqrt < d) :
    Reduced d (advance d.sqrt f) := by
  let s := d.sqrt
  let b := (s + f.p) / f.q
  let x := b * f.q - f.p
  let y := (f.prevQ : Int) + (b : Int) * ((f.p : Int) - (x : Int))
  have pBound : f.p ≤ s := h.p_le
  have positive := h.positive
  have qb : f.q ≤ s + f.p := h.q_le
  have remainder := Nat.mod_lt (s + f.p) positive
  have division : (s + f.p) % f.q + b * f.q = s + f.p := by
    rw [Nat.mul_comm b]; exact Nat.mod_add_div _ _
  have qMultiple : f.q ≤ b * f.q := by
    simpa using Nat.mul_le_mul_right f.q ((Nat.one_le_div_iff positive).mpr qb)
  -- For Q ≤ s the remainder is at most s. For Q > s the quotient is at least one.
  have noUnderflow : f.p ≤ b * f.q := by omega
  have middle : x + f.p = b * f.q := Nat.sub_add_cancel noUnderflow
  have prevQBound : f.q ≤ s + x := by omega
  have xBound : x ≤ s := by omega
  have smallRemainder : s + 1 - x ≤ f.q := by omega
  have castMiddle : (x : Int) = (b : Int) * f.q - f.p := by
    dsimp [x]; rw [Int.ofNat_sub noUnderflow, Int.natCast_mul]
  -- First conserve D in ℤ. Since x² < D and Q > 0, the new Q is positive.
  have conserved : (x : Int) * x + (f.q : Int) * y = (d : Int) := by
    rw [stepIdentity _ _ _ _ _ castMiddle]
    exact congrArg Int.ofNat h.invariant
  have xSmall : x * x < d := Nat.lt_of_le_of_lt (Nat.mul_le_mul xBound xBound) lower
  have castSmall : (x : Int) * x < (d : Int) := Int.ofNat_lt.mpr xSmall
  have yPositive : 0 < y := Int.pos_of_mul_pos_right (by omega : 0 < (f.q : Int) * y) (by omega)
  have inv : x * x + f.q * y.toNat = d := by
    apply Int.ofNat_inj.mp
    simpa only [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt yPositive)]
      using conserved
  change Reduced d ⟨f.q, x, y.toNat⟩
  refine ⟨inv, xBound, by change 0 < y.toNat; omega, ?_, prevQBound⟩
  change y.toNat ≤ s + x
  apply Nat.le_of_not_lt
  intro large
  -- A larger Q' would give Q Q' ≥ (s + 1 − x)(s + 1 + x), hence D ≥ (s + 1)².
  have product := Nat.mul_le_mul (show s + 1 + x ≤ y.toNat by omega) smallRemainder
  rw [← Nat.mul_self_sub_mul_self_eq, Nat.mul_comm y.toNat] at product
  have upper : d < (s + 1) * (s + 1) := Nat.lt_succ_sqrt d
  omega

theorem radicandGap {n : Nat} (odd : n % 2 = 1) :
    (radicand n).sqrt * (radicand n).sqrt < radicand n := by
  have le := Nat.sqrt_le (radicand n)
  have modD := radicandModFour odd
  have mods := squareModFour (radicand n).sqrt
  omega

private theorem reducedAt {n : Nat} (odd : n % 2 = 1) (v : Visit) (member : v ∈ forward n) :
    Reduced (radicand n) v.form :=
  forward_induction (reducedInitial (radicandGap odd))
    (fun _ h => reducedAdvance h (radicandGap odd)) v member

/-- The signed recurrence runs in its unsigned registers on every form here.
Oddness alone excludes a square radicand. -/
theorem forwardInvariant {n : Nat} (odd : n % 2 = 1) (v : Visit) (member : v ∈ forward n) :
    v.form.Invariant (radicand n) := (reducedAt odd v member).invariant

theorem consecutiveInvariant {n : Nat} (odd : n % 2 = 1) {v : Visit} (member : v ∈ forward n) :
    0 < v.form.q ∧ (advance (radicand n).sqrt v.form).Invariant (radicand n) :=
  ⟨(reducedAt odd v member).positive, (reducedAdvance (reducedAt odd v member) (radicandGap odd)).invariant⟩

/-- At an arrival, the preceding Q is at most s + P. On an advance the
quotient is at least one, so the departing Q is at most P + P′. -/
theorem forwardPrevQBound {n : Nat} (odd : n % 2 = 1) {v : Visit} (seen : v ∈ forward n) :
    v.form.prevQ ≤ (radicand n).sqrt + v.form.p := (reducedAt odd v seen).prevQ_le

end Return
