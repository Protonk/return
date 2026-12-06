import Return.Handoff
import Return.Records

namespace Return

def Form.Invariant (f : Form) (d : Nat) : Prop := f.p * f.p + f.prevQ * f.q = d

namespace PrimeKey

/-- The usual divisor definition of primality. -/
def IsPrime (r : Nat) : Prop := 1 < r ∧ ∀ k, k ∣ r → k = 1 ∨ k = r

/-- The argument t is a reduced residue, as in a queue entry or lookup pair. -/
def upperHalf (r t : Nat) : Bool := decide (r < 2 * t)

def compress (entry : Entry) : Nat × Bool := (entry.1, upperHalf entry.1 entry.2)

/-- The walker writes the key and the bit on departure. -/
def bitEntry? (limit : Nat) (f : Form) : Option (Nat × Bool) :=
  (queueEntry? limit f).map compress

/-- Dido reads the committed keys and bits, and the current lookup pair. -/
def bitLookup (queue : List (Nat × Bool)) (query : Entry) : Action :=
  onLookup (queue.contains (compress query)) query.1

theorem keyThreeBit (f : Form) : upperHalf 3 (f.p % 3) = Handoff.residueBit f := by
  change decide _ = decide (f.p % 3 = 2)
  simp only [decide_eq_decide]
  constructor <;> intro h <;> omega

private theorem IsPrime.dvd_mul {r a b : Nat} (prime : IsPrime r) (h : r ∣ a * b) :
    r ∣ a ∨ r ∣ b := by
  rcases prime.2 _ (Nat.gcd_dvd_left r a) with coprime | whole
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left coprime h)
  · exact .inl (whole ▸ Nat.gcd_dvd_right r a)

/-- Distinct ordered roots have positive difference less than r. Hence r
divides their sum, and the only possible positive multiple is r itself. -/
private theorem sum_of_lt {r a b : Nat} (prime : IsPrime r) (lt : a < b) (bound : b < r)
    (squares : b * b % r = a * a % r) : b + a = r := by
  have product : r ∣ (b + a) * (b - a) := by
    rw [← Nat.mul_self_sub_mul_self_eq]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq squares)
  rcases prime.dvd_mul product with sum | diff
  · have lower := Nat.le_of_dvd (by omega : 0 < b + a) sum
    have rem := Nat.mod_eq_zero_of_dvd sum
    rw [Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt (by omega)] at rem
    omega
  · have := Nat.le_of_dvd (by omega : 0 < b - a) diff
    omega

theorem rootsEqualOrOpposite {r t u : Nat} (prime : IsPrime r) (ht : t < r) (hu : u < r)
    (squares : t * t % r = u * u % r) : t = u ∨ t + u = r := by
  by_cases equal : t = u
  · exact .inl equal
  right
  by_cases lt : u < t
  · exact sum_of_lt prime lt ht squares
  · rw [Nat.add_comm]
    exact sum_of_lt prime (by omega) hu squares.symm

theorem halfEqIff {r t u : Nat} (prime : IsPrime r) (ht : t < r) (hu : u < r)
    (squares : t * t % r = u * u % r) : upperHalf r t = upperHalf r u ↔ t = u := by
  constructor
  · intro bits
    rcases rootsEqualOrOpposite prime ht hu squares with equal | opposite
    · exact equal
    · by_cases highT : r < 2 * t <;> by_cases highU : r < 2 * u <;>
        simp [upperHalf, highT, highU] at bits <;> omega
  · rintro rfl
    rfl

private theorem key_dvd (q : Nat) : key q ∣ q := by
  unfold key
  split
  · exact ⟨2, by omega⟩
  · exact Nat.dvd_refl q

theorem squareModRadicand {d r : Nat} {f : Form} (valid : f.Invariant d) (divides : r ∣ f.q) :
    (f.p % r) * (f.p % r) % r = d % r := by
  have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd divides f.prevQ)
  rw [← Nat.mul_mod, ← valid, Nat.add_mod]
  simp [zero]

/-- Fix an entry written by the actual enqueue rule. Its bit compares
correctly with every square of the same prime root and radicand. -/
theorem primeKeyCompression {d limit t : Nat} {f : Form} {e : Square}
    (prime : IsPrime e.root) (before : f.Invariant d)
    (written : queueEntry? limit f = some (e.root, t))
    (atSquare : e.form.Invariant d) (square : e.form.q = e.root * e.root) :
    upperHalf e.root t = upperHalf e.root e.lookupPair.2 ↔ t = e.lookupPair.2 := by
  have pos : 0 < e.root := Nat.lt_trans Nat.zero_lt_one prime.1
  have entry : (key f.q, f.p % key f.q) = (e.root, t) := by
    simp only [queueEntry?] at written
    split at written
    · exact Option.some.inj written
    · contradiction
  obtain ⟨keyEq, residueEq⟩ := Prod.mk.inj entry
  subst t
  rw [keyEq]
  apply halfEqIff prime (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  have divides := key_dvd f.q
  rw [keyEq] at divides
  have squareDiv : e.root ∣ e.form.q := square ▸ Nat.dvd_mul_right _ _
  exact (squareModRadicand before divides).trans (squareModRadicand atSquare squareDiv).symm

/-- One bit is fixed by this departure before the choice of any later
square of root r. The same comparison works for every such square. -/
theorem committedPrimeBit {d limit r t : Nat} {f : Form} (prime : IsPrime r)
    (before : f.Invariant d) (written : queueEntry? limit f = some (r, t)) :
    ∃ bit : Bool, bitEntry? limit f = some (r, bit) ∧
      ∀ e : Square, e.root = r → e.form.Invariant d → e.form.q = r * r →
        (bit = upperHalf r e.lookupPair.2 ↔ t = e.lookupPair.2) := by
  refine ⟨upperHalf r t, ?_, ?_⟩
  · simp [bitEntry?, written, compress]
  · intro e root atSquare square
    subst r
    exact primeKeyCompression prime before written atSquare square

/-- On a valid walk, projecting every entry of the live exact queue preserves
its lookup at any prime square root. Other entries may have composite keys. -/
theorem primeSnapshotLookup {n : Nat} {rule : ListRule} {s : Snapshot}
    (valid : ∀ v ∈ forward n, v.form.Invariant (radicand n))
    (seen : s ∈ snapshots n rule) (prime : IsPrime s.square.root) :
    bitLookup (s.records.queue.map compress) s.square.lookupPair = s.queueAction := by
  obtain ⟨⟨v, hv, tested⟩, sources⟩ := snapshotSources seen
  obtain ⟨form, square⟩ := Visit.square?_spec tested
  have atSquare : s.square.form.Invariant (radicand n) := form ▸ valid v hv
  apply congrArg (onLookup · s.square.root)
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨⟨k, t⟩, live, same⟩
    have keyEq : k = s.square.root := congrArg Prod.fst same
    subst k
    have bits : upperHalf s.square.root t = upperHalf s.square.root s.square.lookupPair.2 :=
      congrArg Prod.snd same
    obtain ⟨departure, visited, written⟩ := sources _ live
    have equal := (primeKeyCompression prime (valid departure visited) written atSquare square).mp bits
    rw [equal] at live
    exact live
  · intro live
    exact ⟨_, live, rfl⟩

end PrimeKey
end Return
