import Return.Advice

namespace Return.WordProbe
open Serial

/-- Address zero is the least significant word. Past the register, reads give zero. -/
def word (width address x : Nat) : Nat := (x >>> (width * address)) % (2^width)

theorem word_outside {w j bound x : Nat} (hj : bound ≤ j) (small : x < 2^(w*bound)) :
    word w j x = 0 := by
  have enough := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left w hj)
  simp [word, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small enough)]

/-- A short certificate can reach the ordinary first handoff without building a full period. -/
def prefixHandoff (n count : Nat) : Option Point :=
  ((collectSnapshots (cutoff (radicand n)) .literal (forwardPrefix n count) 1 ⟨[], []⟩).head?).map
    fun s => ⟨⟨s.square.index, s.square.form⟩, s.ordinal, s.records⟩

theorem prefixHandoff_sound {n count : Nat} {p : Point} (found : prefixHandoff n count = some p) :
    handoff? n = some p := by
  obtain ⟨tail, eq⟩ := forwardPrefix_extends n count
  obtain ⟨s, first, rfl⟩ := Option.map_eq_some_iff.mp found
  unfold handoff? exactPrefix snapshots
  rw [eq]
  have yes := headAppend tail first
  cases h : collectSnapshots (cutoff (radicand n)) .literal (forwardPrefix n count ++ tail) 1 ⟨[], []⟩
    <;> simp_all [exactPrefix.throughStop]
where
  headAppend {L o : Nat} {rec : Records} {pre : List Visit} {s : Snapshot} (tail : List Visit)
      (h : (collectSnapshots L .literal pre o rec).head? = some s) :
      (collectSnapshots L .literal (pre ++ tail) o rec).head? = some s := by
    induction pre generalizing o rec with
    | nil => contradiction
    | cons v vs ih =>
      cases square : v.square? with
      | none => simp only [List.cons_append, collectSnapshots, square] at h ⊢; exact ih h
      | some e => simpa [collectSnapshots, square] using h

/-- All timely source distances. The first symmetry must yield a proper divisor.
    The reversal receives exactly the remaining fuel. -/
def timely (n : Nat) (p : Point) (time : Nat) : List Nat :=
  (List.range (time + 1)).filter fun d => (do
    let q ← forwardAt n d p
    let e ← q.visit.square?
    let .returned hit := reverseSquare n e (time - d) | none
    return decide (d + hit.checks ≤ time) && proper n hit.divisor).getD false

theorem timely_iff {n time d : Nat} {p : Point} :
    d ∈ timely n p time ↔ ∃ q e hit, forwardAt n d p = some q ∧ q.visit.square? = some e ∧
      reverseSquare n e (time - d) = .returned hit ∧ d + hit.checks ≤ time ∧
      proper n hit.divisor = true := by
  simp only [timely, List.mem_filter, List.mem_range]
  cases step : forwardAt n d p with
  | none => simp
  | some q =>
    cases eligible : q.visit.square? with
    | none => simp [eligible]
    | some e =>
      cases result : reverseSquare n e (time - d) with
      | invalid | exhausted => simp [eligible, result]
      | returned hit => simp [eligible, result]; omega

/-- Each listed distance reaches a legal source and its reported checks execute on the board. -/
theorem executes {n time d : Nat} {p : Point} (inside : d ∈ timely n p time) :
    ∃ q e hit, forwardAt n d p = some q ∧
      linear n (.forward q) (List.replicate hit.checks .check) = some (.finished e hit) ∧
      d + hit.checks ≤ time ∧ proper n hit.divisor = true := by
  obtain ⟨q, e, hit, reached, square, result, cost, factor⟩ := timely_iff.mp inside
  exact ⟨q, e, hit, reached, payReversal square result, cost, factor⟩

/-- Even a winning schedule with saves and restores finishes at one of the listed sources. -/
theorem includesWin {n steps time : Nat} {choose : List View → Command} {p : Point}
    {s : Session} {e : Square} {hit : Symmetry} (ran : run n choose steps (.start n p) = some s)
    (won : s.walker.active = .finished e hit) (factor : proper n hit.divisor = true)
    (clock : s.paid.length ≤ time) : e.index - p.visit.index ∈ timely n p time := by
  obtain ⟨d, q, reached, square, index, returned, sub⟩ := factorRoute ran won
  have cost : d + hit.checks ≤ time := by simpa using (Nat.le_trans sub.length_le clock)
  rw [index, Nat.add_sub_cancel_left]
  apply timely_iff.mpr
  have more := reverseSquare_moreFuel returned (time - d - hit.checks)
  rw [show hit.checks + (time - d - hit.checks) = time - d by omega] at more
  exact ⟨q, e, hit, reached, square, more, cost, factor⟩

structure Row where
  fresh : Nat
  wins : List Nat
  deriving DecidableEq, Repr

def ReadsAt (width j : Nat) (rows : List Row) : Prop :=
  ∃ decode : Nat → Nat, ∀ r ∈ rows, decode (word width j r.fresh) ∈ r.wins

/-- The address can depend on the entire common public view, budget and promise.
    The decoder may be any function of that advice and the observed word. -/
def OneRead (width : Nat) (rows : List Row) : Prop :=
  ∃ j, ReadsAt width j rows

theorem oneRead_iff (width : Nat) (rows : List Row) :
    OneRead width rows ↔ ∃ j, ∀ v, ∃ d, ∀ r ∈ rows, word width j r.fresh = v → d ∈ r.wins := by
  constructor
  · rintro ⟨j, decode, ok⟩
    exact ⟨j, fun v => ⟨decode v, fun r hr h => h ▸ ok r hr⟩⟩
  · rintro ⟨j, bucket⟩
    exact ⟨j, fun v => (bucket v).choose, fun r hr => (bucket _).choose_spec r hr rfl⟩

/-- Same remainder and different quotients force a gap of at least one full word. -/
private theorem gap {m a b : Nat} (same : a % m = b % m) (lt : a < b) : a + m ≤ b := by
  have ha := Nat.mod_add_div a m
  have hb := Nat.mod_add_div b m
  have inc : a / m < b / m := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left m h
    omega
  have scaled := Nat.mul_le_mul_left m (show a / m + 1 ≤ b / m from inc)
  rw [Nat.mul_add, Nat.mul_one] at scaled
  omega

/-- At a fixed public handoff, this width condition makes the low word alone identify
    the odd input. It can hold even for a fresh register spanning several machine words. -/
theorem lowWord_identifies {a b width : Nat} {pa pb qa qb : Point}
    (oddA : a % 2 = 1) (oddB : b % 2 = 1)
    (ha : handoff? a = some pa) (hb : handoff? b = some pb)
    (common : publicForm a pa = publicForm b pb)
    (sa : pa.next? a = some qa) (sb : pb.next? b = some qb)
    (narrow : 2 * (radicand a).sqrt ≤ pa.visit.form.q * 2^width)
    (readEq : word width 0 qa.visit.form.q = word width 0 qb.visit.form.q) : a = b := by
  have root : (radicand a).sqrt = (radicand b).sqrt := congrArg PublicForm.sqrt common
  have query : pa.visit.form.query = pb.visit.form.query := congrArg PublicForm.query common
  have middle {n : Nat} {p q : Point} (step : p.next? n = some q) :
      q.visit.form.p = ((radicand n).sqrt + p.visit.form.p) / p.visit.form.q *
        p.visit.form.q - p.visit.form.p := by
    simp [Point.next?, guard] at step
    split at step
    · simp at step; subst q; rfl
    · simp [failure] at step
  have pEq : qa.visit.form.p = qb.visit.form.p := by
    rw [middle sa, middle sb, root, show pa.visit.form.p = pb.visit.form.p from congrArg Prod.fst query,
      show pa.visit.form.q = pb.visit.form.q from congrArg Prod.snd query]
  have ia := (consecutiveObservations oddA (handoffVisit ha) sa).1
  have ib := (consecutiveObservations oddB (handoffVisit hb) sb).1
  change qa.visit.form.p * qa.visit.form.p + pa.visit.form.q * qa.visit.form.q = radicand a at ia
  change qb.visit.form.p * qb.visit.form.p + pb.visit.form.q * qb.visit.form.q = radicand b at ib
  rw [← pEq, ← show pa.visit.form.q = pb.visit.form.q from congrArg Prod.snd query] at ib
  have ua := Nat.lt_succ_sqrt (radicand a)
  have ub := Nat.lt_succ_sqrt (radicand b)
  have la := radicandGap oddA
  have lb := radicandGap oddB
  rw [← root] at ub lb
  simp only [Nat.succ_mul, Nat.mul_succ] at ua ub
  have remainder : qa.visit.form.q % 2^width = qb.visit.form.q % 2^width := by
    simpa [word] using readEq
  have same : qa.visit.form.q = qb.visit.form.q := by
    rcases Nat.lt_trichotomy qa.visit.form.q qb.visit.form.q with lt | eq | gt
    · have scaled := Nat.mul_le_mul_left pa.visit.form.q (gap remainder lt)
      rw [Nat.mul_add] at scaled
      omega
    · exact eq
    · have scaled := Nat.mul_le_mul_left pa.visit.form.q (gap remainder.symm gt)
      rw [Nat.mul_add] at scaled
      omega
  rw [same] at ia
  exact (inputOfRadicand oddA).symm.trans ((congrArg inputOfD (ia.symm.trans ib)).trans (inputOfRadicand oddB))

end Return.WordProbe
