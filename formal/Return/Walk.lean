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

/-- Inspect a short prefix even when the full forward allowance is enormous. -/
def forwardPrefix (n count : Nat) : List Visit :=
  let d := radicand n
  walk d.sqrt (min count (2 * cutoff d + 2)) 1 (initial n)

theorem forwardPrefix_extends (n count : Nat) :
    ∃ tail, forward n = forwardPrefix n count ++ tail := by
  apply extend _ _ _ _ _ (Nat.min_le_right ..)
where
  extend (s k fuel i : Nat) (f : Form) (le : k ≤ fuel) :
      ∃ tail, walk s fuel i f = walk s k i f ++ tail := by
    induction k generalizing fuel i f with
    | zero => exact ⟨_, rfl⟩
    | succ k ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        by_cases period : i % 2 = 0 ∧ f.q = 1
        · exact ⟨[], by simp [walk, period]⟩
        · obtain ⟨tail, eq⟩ := ih fuel (i+1) (advance s f) (by omega)
          exact ⟨tail, by simp [walk, period, eq]⟩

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
def completeForm? (d prevQ p : Nat) : Option Form := do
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

inductive ReverseStep where
  | more (next : Form)
  | symmetry (p nextP q divisor : Nat)
  | invalid
  deriving Repr, DecidableEq

/-- One equality check, including extraction and the divisor guard on a hit. -/
def reverseStep (n d s : Nat) (f : Form) : ReverseStep :=
  let nextP := ((s + f.p) / f.q) * f.q - f.p
  if nextP = f.p then
    let divisor := key f.q
    if divisor != 0 && n % divisor == 0 then .symmetry f.p nextP f.q divisor else .invalid
  else
    match completeForm? d f.q nextP with
    | some next => .more next
    | none => .invalid

def reverseChecks (n d s : Nat) : Nat → Nat → Form → Reversal
  | 0, _, _ => .exhausted
  | fuel + 1, done, f =>
    match reverseStep n d s f with
    | .more next => reverseChecks n d s fuel (done + 1) next
    | .symmetry p nextP q div => .returned ⟨done + 1, p, nextP, q, div⟩
    | .invalid => .invalid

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

theorem congruentSquareGap {n s : Nat} {e : Square} (square : e.form.q = e.root * e.root)
    (valid : e.form.p * e.form.p + e.form.prevQ * e.form.q = radicand n)
    (congr : e.form.p % e.root = s % e.root) : e.root ∣ radicand n - s * s := by
  have multiple : e.root ∣ e.form.prevQ * e.form.q :=
    Nat.dvd_mul_left_of_dvd (square ▸ Nat.dvd_mul_right _ _) _
  have sameSquare : radicand n % e.root = (s * s) % e.root := by
    rw [← valid, Nat.add_mod, Nat.mod_eq_zero_of_dvd multiple, Nat.add_zero, Nat.mod_mod,
      Nat.mul_mod, Nat.mul_mod s, congr]
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq sameSquare)

/-- The middle coefficient of the inverse root reaches s when the public
residue agrees with s. The invariant supplies the exact division by r. -/
theorem inverseRootAtS {n s : Nat} {e : Square} (root : (radicand n).sqrt = s)
    (even : e.index % 2 = 0) (positive : 0 < e.root) (square : e.form.q = e.root * e.root)
    (valid : e.form.p * e.form.p + e.form.prevQ * e.form.q = radicand n)
    (le : e.form.p ≤ s) (congr : e.form.p % e.root = s % e.root) (gap : s * s < radicand n) :
    inverseRoot? n e = some ⟨e.root, s, (radicand n - s * s) / e.root⟩ := by
  have correction := Nat.sub_mod_eq_zero_of_mod_eq congr.symm
  have divisible := Nat.mod_eq_zero_of_dvd (congruentSquareGap square valid congr)
  rw [square] at valid
  simp [inverseRoot?, completeForm?, guard, root, even, Nat.ne_of_gt positive, square, le,
    valid, correction, gap, divisible]

/-- Any positive reverse allowance suffices. At this symmetry the evaluator
still checks the extracted end coefficient against the original input. -/
theorem reverseSquareFirstCheck {n s r g : Nat} {e : Square} (fuel : Nat)
    (root : (radicand n).sqrt = s) (start : inverseRoot? n e = some ⟨r, s, g⟩)
    (positive : 0 < g) (divides : g ∣ 2 * s) :
    reverseSquare n e (fuel + 1) =
      if key g ≠ 0 ∧ key g ∣ n then .returned ⟨1, s, s, g, key g⟩ else .invalid := by
  have symmetry : (s + s) / g * g - s = s := by
    rw [← Nat.two_mul, Nat.div_mul_cancel divides]; omega
  have nonzero : key g ≠ 0 := by unfold key; split <;> omega
  by_cases exactDiv : n % key g = 0 <;>
    simp [reverseSquare, start, root, reverseChecks, reverseStep, symmetry, nonzero,
      Nat.dvd_iff_mod_eq_zero, exactDiv]

/-- Four actual arrivals, including the fourth even when it is a stop. -/
theorem forwardFirstFour {n : Nat} {a b c d : Form} (enough : 1 ≤ cutoff (radicand n))
    (start : initial n = a) (ab : advance (radicand n).sqrt a = b)
    (bc : advance (radicand n).sqrt b = c) (cd : advance (radicand n).sqrt c = d)
    (continues : b.q ≠ 1) : ∃ tail, forward n = ⟨1, a⟩ :: ⟨2, b⟩ :: ⟨3, c⟩ :: ⟨4, d⟩ :: tail := by
  obtain ⟨fuel, hf⟩ : ∃ fuel, 2 * cutoff (radicand n) + 2 = fuel + 4 :=
    ⟨2 * cutoff (radicand n) - 2, by omega⟩
  simp only [forward]
  rw [hf, start]
  simp [walk, ab, bc, cd, continues]

/-- Once equality is reached, extra reverse fuel preserves the same first hit. -/
theorem reverseSquare_moreFuel {n fuel : Nat} {e : Square} {hit : Symmetry}
    (found : reverseSquare n e fuel = .returned hit) (extra : Nat) :
    reverseSquare n e (fuel + extra) = .returned hit := by
  cases init : inverseRoot? n e with
  | none => simp [reverseSquare, init] at found
  | some f =>
    simp only [reverseSquare, init] at found ⊢
    exact extend _ _ found
where
  extend (done : Nat) (f : Form)
      (ok : reverseChecks n (radicand n) (radicand n).sqrt fuel done f = .returned hit) :
      reverseChecks n (radicand n) (radicand n).sqrt (fuel + extra) done f = .returned hit := by
    clear found
    induction fuel generalizing done f with
    | zero => contradiction
    | succ k ih =>
      rw [Nat.succ_add, reverseChecks]
      cases one : reverseStep n (radicand n) (radicand n).sqrt f <;>
        simp only [reverseChecks, one] at ok <;> first | apply ih; exact ok | exact ok

/-- A checked segment from initialization is a prefix of the ordinary walk.
The certificate supplies each recurrence and rules out an early period. -/
theorem forwardSegment {n count : Nat} (forms : Nat → Form)
    (enough : count ≤ 2 * cutoff (radicand n) + 2) (init : initial n = forms 1)
    (step : ∀ i, 1 ≤ i → i < 1 + count → advance (radicand n).sqrt (forms i) = forms (i+1))
    (continues : ∀ i, 1 ≤ i → i < 1 + count → ¬(i % 2 = 0 ∧ (forms i).q = 1)) :
    ∃ tail, forward n = ((List.range' 1 count).map fun i => (⟨i, forms i⟩ : Visit)) ++ tail := by
  unfold forward
  rw [init]
  exact segment count _ 1 enough (by omega) (by omega)
where
  segment (k fuel i : Nat) (space : k ≤ fuel) (lo : 1 ≤ i) (hi : i + k ≤ 1 + count) :
      ∃ tail, walk (radicand n).sqrt fuel i (forms i) =
        ((List.range' i k).map fun t => (⟨t, forms t⟩ : Visit)) ++ tail := by
    induction k generalizing fuel i with
    | zero => exact ⟨_, rfl⟩
    | succ k ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        obtain ⟨tail, rest⟩ := ih fuel (i+1) (by omega) (by omega) (by omega)
        exact ⟨tail, by simp [walk, continues i lo (by omega), step i lo (by omega), List.range', rest]⟩

end Return
