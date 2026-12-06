import Return.Polynomial
import Return.PrefixFamily

namespace Return.Certificate
open Poly

structure PForm where
  prevQ : Poly
  p : Poly
  q : Poly
  deriving Inhabited

def PForm.atIndex (f : PForm) (j : Nat) : Form := ⟨eval j f.prevQ, eval j f.p, eval j f.q⟩

abbrev FloorOK (a q b : Poly) : Prop :=
  le (mul b q) a = true ∧ lt a (mul (add b [1]) q) = true

theorem floor_sound {a q b : Poly} (ok : FloorOK a q b) (j : Nat) :
    eval j a / eval j q = eval j b := by
  exact Nat.div_eq_of_lt_le (by simpa using le_sound ok.1 j) (by simpa using lt_sound ok.2 j)

abbrev MiddleOK (s : Poly) (f : PForm) (b p : Poly) : Prop :=
  FloorOK (add s f.p) f.q b ∧ eq (mul b f.q) (add p f.p) = true

theorem middle_sound {s b p : Poly} {f : PForm} (ok : MiddleOK s f b p) (j : Nat) :
    let h := f.atIndex j
    (eval j s + h.p) / h.q = eval j b ∧ eval j b * h.q - h.p = eval j p := by
  have prod := eq_sound ok.2 j
  simp only [eval_mul, eval_add] at prod
  exact ⟨by simpa [PForm.atIndex] using floor_sound ok.1 j, by simp [PForm.atIndex, prod]⟩

abbrev ForwardOK (s : Poly) (f g : PForm) (b : Poly) : Prop :=
  MiddleOK s f b g.p ∧ eq g.prevQ f.q = true ∧
  eq (add f.prevQ (mul b f.p)) (add g.q (mul b g.p)) = true

theorem forward_sound {s b : Poly} {f g : PForm} (ok : ForwardOK s f g b) (j : Nat) :
    advance (eval j s) (f.atIndex j) = g.atIndex j := by
  obtain ⟨div, mid⟩ := middle_sound ok.1 j
  simp only [PForm.atIndex] at div mid
  have prev := eq_sound ok.2.1 j
  have conserved := eq_sound ok.2.2 j
  simp only [eval_add, eval_mul] at conserved
  have signed : (↑(eval j f.prevQ) : Int) + ↑(eval j b) * (↑(eval j f.p) - ↑(eval j g.p)) =
      ↑(eval j g.q) := by
    have ints : ((eval j f.prevQ + eval j b * eval j f.p : Nat) : Int) =
        ↑(eval j g.q + eval j b * eval j g.p) := congrArg Int.ofNat conserved
    simp only [Int.natCast_add, Int.natCast_mul] at ints
    rw [Int.mul_sub]; omega
  simp only [advance, div, mid, PForm.atIndex, prev, signed, Int.toNat_natCast]

abbrev Valid (d : Poly) (f : PForm) : Prop :=
  eq (add (mul f.p f.p) (mul f.prevQ f.q)) d = true

theorem invariant_sound {d : Poly} {f : PForm} (ok : Valid d f) (j : Nat) :
    (f.atIndex j).Invariant (eval j d) := by
  simpa [Form.Invariant, PForm.atIndex] using eq_sound ok j

private theorem exactForm {d : Nat} {f : Form} (valid : f.Invariant d)
    (a : 0 < f.prevQ) (q : 0 < f.q) : completeForm? d f.prevQ f.p = some f := by
  unfold Form.Invariant at valid
  have prod := Nat.mul_pos a q
  have small : f.p * f.p < d := by omega
  have gap : d - f.p * f.p = f.prevQ * f.q := by omega
  simp [completeForm?, guard, Nat.ne_of_gt a, small, gap, Nat.mul_div_cancel_left _ a]

abbrev InverseOK (d s r : Poly) (f g : PForm) (quot rem : Poly) : Prop :=
  Valid d f ∧ Valid d g ∧ eq g.prevQ r = true ∧ eq f.q (mul r r) = true ∧
  eq s (add g.p rem) = true ∧ eq g.p (add f.p (mul quot r)) = true ∧
  lt rem r = true ∧ lt [0] g.q = true

theorem inverse_sound {n idx j : Nat} {d s r quot rem : Poly} {f g : PForm}
    (rad : radicand n = eval j d) (root : (radicand n).sqrt = eval j s)
    (even : idx % 2 = 0) (ok : InverseOK d s r f g quot rem) :
    inverseRoot? n ⟨idx, f.atIndex j, eval j r⟩ = some (g.atIndex j) := by
  obtain ⟨vf, vg, first, square, top, shift, bound, positive⟩ := ok
  have eqR := eq_sound first j
  have sq := eq_sound square j
  have topEq := eq_sound top j
  have shifted := eq_sound shift j
  have remLt := lt_sound bound j
  have pos := lt_sound positive j
  simp only [eval_const, eval_add, eval_mul] at sq topEq shifted pos
  have diff : eval j s - eval j f.p = eval j rem + eval j quot * eval j r := by omega
  have adjust : eval j s - (eval j s - eval j f.p) % eval j r = eval j g.p := by
    rw [diff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt remLt]; omega
  have finish := exactForm (invariant_sound vg j) (by change 0 < eval j g.prevQ; omega)
    (by exact pos)
  have inv := invariant_sound vf j
  simp only [Form.Invariant, PForm.atIndex] at inv
  simp only [PForm.atIndex, eqR] at finish
  rw [rad] at root
  simp [inverseRoot?, root, rad, guard, even, PForm.atIndex, inv, adjust, ← sq,
    show eval j f.p ≤ eval j s by omega, show eval j r ≠ 0 by omega, finish, eqR]

abbrev MoreOK (d s : Poly) (f g : PForm) (b : Poly) : Prop :=
  MiddleOK s f b g.p ∧ (lt g.p f.p || lt f.p g.p) = true ∧
  eq g.prevQ f.q = true ∧ Valid d g ∧ lt [0] g.prevQ = true ∧ lt [0] g.q = true

theorem more_sound {d s b : Poly} {f g : PForm} (ok : MoreOK d s f g b) (n j : Nat) :
    reverseStep n (eval j d) (eval j s) (f.atIndex j) = .more (g.atIndex j) := by
  obtain ⟨mid, diff, prev, valid, a, q⟩ := ok
  obtain ⟨div, middle⟩ := middle_sound mid j
  simp only [PForm.atIndex] at div middle
  have neq : eval j g.p ≠ eval j f.p := by
    rcases Bool.or_eq_true_iff.mp diff with l | r
    · exact Nat.ne_of_lt (lt_sound l j)
    · exact Nat.ne_of_gt (lt_sound r j)
  have complete := exactForm (invariant_sound valid j) (by simpa [PForm.atIndex] using lt_sound a j)
    (by simpa [PForm.atIndex] using lt_sound q j)
  simp only [PForm.atIndex, eq_sound prev j] at complete
  simp [reverseStep, div, middle, PForm.atIndex, neq, complete, eq_sound prev j]

abbrev HitOK (n s : Poly) (f : PForm) (b divisor cofactor : Poly) (halve : Bool) : Prop :=
  MiddleOK s f b f.p ∧ eq f.q (if halve then scale 2 divisor else divisor) = true ∧
  residue 2 (if halve then 0 else 1) f.q = true ∧ eq n (mul cofactor divisor) = true ∧
  lt [1] divisor = true ∧ lt divisor n = true

theorem hit_sound {n s b divisor cofactor : Poly} {halve : Bool} {f : PForm}
    (ok : HitOK n s f b divisor cofactor halve) (j : Nat) :
    (∀ d, reverseStep (eval j n) d (eval j s) (f.atIndex j) =
      .symmetry (eval j f.p) (eval j f.p) (eval j f.q) (eval j divisor)) ∧
    proper (eval j n) (eval j divisor) = true := by
  obtain ⟨mid, div, parity, product, nonunit, small⟩ := ok
  obtain ⟨quot, equal⟩ := middle_sound mid j
  simp only [PForm.atIndex] at quot equal
  have extract : key (eval j f.q) = eval j divisor := by
    have form := eq_sound div j
    have par := residue_sound parity j
    cases halve <;> simp_all [key]
  have factors := eq_sound product j
  simp only [eval_mul] at factors
  have divides : eval j n % eval j divisor = 0 := by simp [factors]
  have one : 1 < eval j divisor := by simpa using lt_sound nonunit j
  have bound := lt_sound small j
  exact ⟨fun d => by simp [reverseStep, quot, equal, PForm.atIndex, extract, divides,
    show eval j divisor ≠ 0 by omega], by simp [proper, one, bound, divides]⟩

/-- Stitch the individual equality comparisons into the original reverse
evaluator. Only the last step may return. -/
theorem checkedReversal (n d s count : Nat) (forms : Nat → Form) (hit : Symmetry)
    (positive : 0 < count) (length : hit.checks = count)
    (next : ∀ i, i + 1 < count → reverseStep n d s (forms i) = .more (forms (i+1)))
    (last : reverseStep n d s (forms (count-1)) = .symmetry hit.p hit.nextP hit.q hit.divisor) :
    reverseChecks n d s count 0 (forms 0) = .returned hit := by
  apply loop count 0 (Nat.zero_add _) positive
where
  loop (fuel done : Nat) (total : done + fuel = count) (pos : 0 < fuel) :
      reverseChecks n d s fuel done (forms done) = .returned hit := by
    induction fuel generalizing done with
    | zero => omega
    | succ k ih =>
      rw [reverseChecks]
      cases k with
      | zero =>
        rw [show done = count - 1 by omega, last]
        change Reversal.returned ⟨count-1+1, hit.p, hit.nextP, hit.q, hit.divisor⟩ = _
        rw [show count-1+1 = hit.checks by omega]
      | succ k => rw [next done (by omega)]; exact ih _ (by omega) (by omega)

end Return.Certificate
