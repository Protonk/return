import Return.PrimeKey

namespace Return

private theorem coprimeTwo {x : Nat} (odd : x % 2 = 1) : x.Coprime 2 := by
  change x.gcd 2 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec 2 x, odd]
  decide

/-- At this symmetry the normalized end coefficient divides the original
input, including when initialization doubled it. -/
private theorem divisorAtS {n s r g : Nat} (valid : s * s + r * g = radicand n)
    (divides : g ∣ 2 * s) : key g ∣ n := by
  have middle : key g ∣ s := by
    unfold key
    split
    · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rwa [show 2 * (g / 2) = g by omega]
    · exact (coprimeTwo (by omega)).dvd_of_dvd_mul_left divides
  have inD : key g ∣ radicand n := valid ▸ Nat.dvd_add (Nat.dvd_mul_right_of_dvd middle s)
    (Nat.dvd_mul_left_of_dvd (PrimeKey.key_dvd g) r)
  unfold radicand at inD valid
  split at inD
  · rename_i doubled
    apply Nat.Coprime.dvd_of_dvd_mul_left _ inD
    apply coprimeTwo
    apply Decidable.byContradiction
    intro even
    have two : 2 ∣ key g := by omega
    have four : 4 ∣ g := by unfold key at two; split at two <;> omega
    have twoS := Nat.dvd_trans two middle
    have impossible := Nat.dvd_add (Nat.mul_dvd_mul twoS twoS) (Nat.dvd_mul_left_of_dvd four r)
    rw [if_pos doubled] at valid
    rw [valid] at impossible
    omega
  · exact inD

/-- A congruent square with positive gap quotient g dividing 2s finishes
on check one. The checked divisor is g for odd g and g/2 for even g. -/
theorem immediateReturn {n s g : Nat} {e : Square} (root : (radicand n).sqrt = s)
    (even : e.index % 2 = 0) (rootPos : 0 < e.root) (square : e.form.q = e.root * e.root)
    (valid : e.form.Invariant (radicand n)) (le : e.form.p ≤ s)
    (congr : e.form.p % e.root = s % e.root) (quot : (radicand n - s * s) / e.root = g)
    (positive : 0 < g) (divides : g ∣ 2 * s) :
    inverseRoot? n e = some ⟨e.root, s, g⟩ ∧ key g ∣ n ∧
    ∀ fuel, reverseSquare n e (fuel + 1) = .returned ⟨1, s, s, g, key g⟩ := by
  have gap : s * s < radicand n := by
    apply Nat.lt_of_not_ge
    intro small
    rw [Nat.sub_eq_zero_of_le small, Nat.zero_div] at quot
    omega
  have start := inverseRootAtS root even rootPos square valid le congr gap
  rw [quot] at start
  have product := Nat.div_mul_cancel (congruentSquareGap square valid congr)
  rw [quot, Nat.mul_comm] at product
  have divisor := divisorAtS (show s * s + e.root * g = radicand n by omega) divides
  refine ⟨start, divisor, fun fuel => ?_⟩
  rw [reverseSquareFirstCheck fuel root start positive divides, if_pos]
  exact ⟨by unfold key; split <;> omega, divisor⟩

end Return
