import Return.ForwardInvariant

namespace Return.LocalSigns
open PrimeKey

/-- Bounded divisor test used when factoring a queue key. -/
def primeTest (p : Nat) : Bool :=
  decide (1 < p ∧ ∀ k : Fin p, k.val ∣ p → k.val = 1)

def primeDivisors (r : Nat) : List Nat :=
  (List.range (r + 1)).filter (fun p => decide (p ∣ r) && primeTest p)

def signs (r t : Nat) : List Bool := (primeDivisors r).map (fun p => upperHalf p (t % p))

def encode (a : Entry) : Nat × List Bool := (a.1, signs a.1 a.2)

theorem primeTest_iff {p : Nat} : primeTest p = true ↔ IsPrime p := by
  simp only [primeTest, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, test⟩
    refine ⟨hp, fun k divisor => ?_⟩
    have le := Nat.le_of_dvd (by omega) divisor
    by_cases eq : k = p
    · exact .inr eq
    · exact .inl (test ⟨k, by omega⟩ divisor)
  · rintro ⟨hp, prime⟩
    refine ⟨hp, fun k divisor => ?_⟩
    rcases prime k divisor with one | whole
    · exact one
    · have := k.isLt; omega

theorem memPrimeDivisors {p r : Nat} (pos : 0 < r) :
    p ∈ primeDivisors r ↔ IsPrime p ∧ p ∣ r := by
  simp only [primeDivisors, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, primeTest_iff]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun ⟨hp, hd⟩ => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd pos hd), hd, hp⟩⟩

/-- One bit for each distinct prime in increasing order. -/
theorem signCount (r t : Nat) :
    (primeDivisors r).Nodup ∧ (signs r t).length = (primeDivisors r).length := by
  exact ⟨List.nodup_range.filter _, List.length_map _⟩

private theorem existsPrime {n : Nat} (big : 1 < n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases composite : ∃ k, k ∣ n ∧ k ≠ 1 ∧ k ≠ n
    · obtain ⟨k, hd, h1, hn⟩ := composite
      have pos := Nat.pos_of_dvd_of_pos hd (by omega)
      have le := Nat.le_of_dvd (by omega) hd
      obtain ⟨p, hp, hpk⟩ := ih k (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpk hd⟩
    · refine ⟨n, ⟨big, fun k hd => ?_⟩, Nat.dvd_refl _⟩
      by_cases one : k = 1
      · exact .inl one
      · exact .inr (Decidable.byContradiction fun hn => composite ⟨k, hd, one, hn⟩)

private theorem coprimeOfNoPrime {r x : Nat} (pos : 0 < r)
    (exclusive : ∀ p, IsPrime p → p ∣ r → ¬ p ∣ x) : r.Coprime x := by
  have gpos := Nat.gcd_pos_of_pos_left x pos
  by_cases h : r.gcd x = 1
  · exact h
  · obtain ⟨p, hp, hpg⟩ := existsPrime (by omega : 1 < r.gcd x)
    exact False.elim (exclusive p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_left ..))
      (Nat.dvd_trans hpg (Nat.gcd_dvd_right ..)))

private theorem primeCoprime {p x : Nat} (prime : IsPrime p) (h : ¬ p ∣ x) : p.Coprime x := by
  rcases prime.2 _ (Nat.gcd_dvd_left p x) with one | full
  · exact one
  · exact False.elim (h (full ▸ Nat.gcd_dvd_right p x))

private theorem notDvdTwo {p r : Nat} (prime : IsPrime p) (divisor : p ∣ r) (odd : r % 2 = 1) :
    ¬ p ∣ 2 := by
  intro two
  have le := Nat.le_of_dvd (by decide) two
  have := prime.1
  have eq : p = 2 := by omega
  subst p
  have := Nat.mod_eq_zero_of_dvd divisor
  omega

def Squarefree (n : Nat) : Prop := ∀ k, 1 < k → ¬ k * k ∣ n

theorem rootOddCoprime {n : Nat} {e : Square} (odd : n % 2 = 1) (free : Squarefree n)
    (inv : e.form.Invariant (radicand n)) (sq : e.form.q = e.root * e.root) :
    e.root % 2 = 1 ∧ e.root.Coprime (radicand n) := by
  have rootOdd : e.root % 2 = 1 := by
    apply Decidable.byContradiction
    intro bad
    have even : 2 ∣ e.root := Nat.dvd_of_mod_eq_zero (by omega)
    have four : 4 ∣ e.form.q := sq ▸ Nat.mul_dvd_mul even even
    have congr := PrimeKey.squareModRadicand inv four
    rw [← Nat.mul_mod] at congr
    have := squareModFour e.form.p
    have := radicandModFour odd
    omega
  refine ⟨rootOdd, coprimeOfNoPrime (by omega) ?_⟩
  intro p prime pr pd
  have ppq : p * p ∣ e.form.q := sq ▸ Nat.mul_dvd_mul pr pr
  have pq : p ∣ e.form.q := Nat.dvd_trans (Nat.dvd_mul_right p p) ppq
  have psq : p ∣ e.form.p * e.form.p := (Nat.dvd_add_iff_left
    (Nat.dvd_mul_left_of_dvd pq e.form.prevQ)).mpr (inv ▸ pd)
  have pm : p ∣ e.form.p := (prime.dvd_mul psq).elim id id
  have ppd : p * p ∣ radicand n := inv ▸ Nat.dvd_add (Nat.mul_dvd_mul pm pm)
    (Nat.dvd_mul_left_of_dvd ppq e.form.prevQ)
  apply free p prime.1
  unfold radicand at ppd
  split at ppd
  · have cop := primeCoprime prime (notDvdTwo prime pr rootOdd)
    exact (cop.mul_left cop).dvd_of_dvd_mul_left ppd
  · exact ppd

theorem eligibleRootOddCoprime {n : Nat} {e : Square} (odd : n % 2 = 1) (free : Squarefree n)
    (eligible : e ∈ eligibleSquares n) : e.root % 2 = 1 ∧ e.root.Coprime (radicand n) := by
  obtain ⟨v, hv, tested⟩ := List.mem_filterMap.mp eligible
  obtain ⟨form, sq⟩ := Visit.square?_spec tested
  exact rootOddCoprime odd free (form ▸ forwardInvariant odd v hv) sq

private theorem reduceMod {a b r p : Nat} (divisor : p ∣ r) (eq : a % r = b % r) : a % p = b % p := by
  simpa only [Nat.mod_mod_of_dvd _ divisor] using congrArg (· % p) eq

private theorem dividesProduct {a b m : Nat} (sq : a * a % m = b * b % m) : m ∣ (a + b) * (a - b) := by
  rw [← Nat.mul_self_sub_mul_self_eq]
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq sq)

private theorem modEqOfDifference {a b m : Nat} (le : b ≤ a) (hd : m ∣ a - b) : a % m = b % m := by
  calc a % m = ((a - b) + b) % m := by rw [Nat.sub_add_cancel le]
       _ = b % m := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]; simp

private theorem cancelSum {a b m : Nat} (cop : m.Coprime (a + b)) (sq : a * a % m = b * b % m) :
    a % m = b % m := by
  rcases Nat.le_total b a with le | le
  · exact modEqOfDifference le (cop.dvd_of_dvd_mul_left (dividesProduct sq))
  · rw [Nat.add_comm] at cop
    exact (modEqOfDifference le (cop.dvd_of_dvd_mul_left (dividesProduct sq.symm))).symm

/-- At an odd prime power a pair of unit roots has one local sign. -/
theorem primePowerRoots {p a b : Nat} (e : Nat) (prime : IsPrime p) (odd : p % 2 = 1)
    (unitA : ¬ p ∣ a) (unitB : ¬ p ∣ b) (sq : a * a % p ^ e = b * b % p ^ e) :
    a % p ^ e = b % p ^ e ∨ p ^ e ∣ a + b := by
  by_cases sum : p ∣ a + b
  · right
    rcases Nat.le_total b a with le | le
    · exact ordered prime odd unitB le sum sq
    · rw [Nat.add_comm] at sum ⊢
      exact ordered prime odd unitA le sum sq.symm
  · exact .inl (cancelSum ((primeCoprime prime sum).pow_left e) sq)
where
  ordered {a b : Nat} (hp : IsPrime p) (ho : p % 2 = 1) (unit : ¬ p ∣ b) (le : b ≤ a)
      (sum : p ∣ a + b) (sq : a * a % p ^ e = b * b % p ^ e) : p ^ e ∣ a + b := by
    have nd : ¬ p ∣ a - b := by
      intro diff
      have twice := Nat.dvd_sub sum diff
      rw [show a + b - (a - b) = 2 * b by omega] at twice
      exact (hp.dvd_mul twice).elim (notDvdTwo hp (Nat.dvd_refl _) ho) unit
    exact ((primeCoprime hp nd).pow_left e).dvd_of_dvd_mul_right (dividesProduct sq)

private theorem noCommonSum {p t u : Nat} (hp : IsPrime p) (odd : ¬ p ∣ 2) (unit : ¬ p ∣ u)
    (same : t % p = u % p) : ¬ p ∣ t + u := by
  intro sum
  have twice : p ∣ 2 * u := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.two_mul, ← Nat.add_mod_eq_add_mod_right u same, Nat.mod_eq_zero_of_dvd sum]
  exact (hp.dvd_mul twice).elim odd unit

/-- One sign modulo p resolves equality modulo the entire positive power.
The exponent does not enter the stored bit. -/
theorem primePowerSign {p t u : Nat} (e : Nat) (prime : IsPrime p) (odd : p % 2 = 1)
    (unit : ¬ p ∣ u) (sq : t * t % p ^ (e + 1) = u * u % p ^ (e + 1)) :
    upperHalf p (t % p) = upperHalf p (u % p) ↔ t % p ^ (e + 1) = u % p ^ (e + 1) := by
  have hd : p ∣ p ^ (e + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have localSq := reduceMod hd sq
  rw [Nat.mul_mod t t, Nat.mul_mod u u] at localSq
  have pos := Nat.lt_trans Nat.zero_lt_one prime.1
  refine ⟨fun bits => ?_, fun equal => congrArg _ (reduceMod hd equal)⟩
  have same := (halfEqIff prime (Nat.mod_lt t pos) (Nat.mod_lt u pos) localSq).mp bits
  have nd := noCommonSum prime (notDvdTwo prime (Nat.dvd_refl _) odd) unit same
  exact cancelSum ((primeCoprime prime nd).pow_left _) sq

/-- Assemble all local signs without constructing a CRT representative.
Equal signs exclude every prime of r from t + u, so the entire modulus,
including its repeated factors, divides the difference. -/
theorem signsEqIff {r d t u : Nat} (odd : r % 2 = 1) (unit : r.Coprime d)
    (ht : t < r) (hu : u < r) (ts : t * t % r = d % r) (us : u * u % r = d % r) :
    signs r t = signs r u ↔ t = u := by
  refine ⟨fun equal => ?_, fun h => h ▸ rfl⟩
  have cop : r.Coprime (t + u) := by
    apply coprimeOfNoPrime (by omega)
    intro p hp pr dividesSum
    have ppos := Nat.lt_trans Nat.zero_lt_one hp.1
    have localSq := reduceMod pr (ts.trans us.symm)
    rw [Nat.mul_mod t t, Nat.mul_mod u u] at localSq
    have bits := List.map_inj_left.mp equal p ((memPrimeDivisors (by omega)).mpr ⟨hp, pr⟩)
    have residue := (halfEqIff hp (Nat.mod_lt t ppos) (Nat.mod_lt u ppos) localSq).mp bits
    apply noCommonSum hp (notDvdTwo hp pr odd) _ residue dividesSum
    intro pu
    have pd : p ∣ d := Nat.dvd_of_mod_eq_zero ((reduceMod pr us).symm.trans
      (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd pu u)))
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 pr pd unit
  simpa only [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] using cancelSum cop (ts.trans us.symm)

end Return.LocalSigns
