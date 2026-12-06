import Return.DeadlineData

namespace Return.DeadlineFamily
open Certificate Poly

def s (j : Nat) := eval j sqrtPoly
def input (j : Nat) (h : Side) := eval j (inputPoly h)

def row (h : Side) (i : Nat) : Row := (outward h)[i-1]?.getD default
def formPoly (h : Side) (i : Nat) : PForm :=
  ⟨if i = 1 then [1] else (row h (i-1)).q, (row h i).p, (row h i).q⟩
def visit (j : Nat) (h : Side) (i : Nat) : Visit := ⟨i, (formPoly h i).atIndex j⟩

def rootPoly (h : Side) (i : Nat) : Option Poly :=
  if i = 20 then some [3] else if h = .second ∧ i = 22 then some (inverse .second22).root else none

def square (j : Nat) (h : Side) (i : Nat) (r : Poly) : Square :=
  ⟨i, (visit j h i).form, eval j r⟩

private def queryOK (h : Side) (i : Nat) : Bool :=
  if i % 2 != 0 then (rootPoly h i).isNone else
    match rootPoly h i with
    | some r => lt [1] r && eq (row h i).q (mul r r)
    | none => nonsquare ((moduli h)[i/2-1]?.getD 0) (row h i).q

theorem radicand_eq (j : Nat) (h : Side) : radicand (input j h) = input j h := by
  have cert : residue 4 3 (inputPoly h) = true := by cases h <;> decide +kernel
  have odd := residue_sound cert j
  simp [radicand, input, odd]

theorem inputOdd (j : Nat) (h : Side) : input j h % 2 = 1 := by
  have cert : residue 2 1 (inputPoly h) = true := by cases h <;> decide +kernel
  exact residue_sound cert j

theorem inputSqrt (j : Nat) (h : Side) : (input j h).sqrt = s j := by
  have cert : le (mul sqrtPoly sqrtPoly) (inputPoly h) = true ∧
      lt (inputPoly h) (mul (add sqrtPoly [1]) (add sqrtPoly [1])) = true := by
    cases h <;> decide +kernel
  have lower := PrefixFamily.le_sqrt_of_square_le (by simpa using le_sound cert.1 j)
  have upper := PrefixFamily.sqrt_lt_of_lt_square (by simpa using lt_sound cert.2 j)
  change (eval j (inputPoly h)).sqrt = eval j sqrtPoly
  omega

theorem opening (j : Nat) (h : Side) : initial (input j h) = (visit j h 1).form := by
  have cert : eq (inputPoly h) (add (mul sqrtPoly sqrtPoly) (row h 1).q) = true ∧
      eq (row h 1).p sqrtPoly = true := by cases h <;> decide +kernel
  have gap := eq_sound cert.1 j
  simp only [eval_add, eval_mul] at gap
  simp only [initial, radicand_eq, inputSqrt]
  simp [s, input, visit, formPoly, PForm.atIndex, eq_sound cert.2 j, gap]

theorem sendBit (j : Nat) (h : Side) :
    decide ((initial (input j h)).q > (radicand (input j h)).sqrt) = (h == .first) := by
  rw [opening, radicand_eq, inputSqrt]
  change decide (eval j sqrtPoly < eval j (row h 1).q) = _
  cases h with
  | first => exact decide_eq_true (lt_sound (by decide +kernel : lt sqrtPoly (row .first 1).q = true) j)
  | second => exact decide_eq_false (Nat.not_lt.mpr (le_sound (by decide +kernel : le (row .second 1).q sqrtPoly = true) j))

theorem atTwenty (j : Nat) (h : Side) : (visit j h 20).form.query = (s j - 7, 9) := by
  have cert : eq sqrtPoly (add (row h 20).p [7]) = true ∧ eq (row h 20).q [9] = true := by
    cases h <;> decide +kernel
  simp [visit, Form.query, PForm.atIndex, formPoly, s, eq_sound cert.1 j, eq_sound cert.2 j]

private theorem forwardCert (h : Side) : ∀ x : Fin 30, ForwardOK sqrtPoly
    (formPoly h (x.val+1)) (formPoly h (x.val+2)) (row h (x.val+1)).quotient := by
  cases h <;> decide +kernel

theorem forwardStep (j : Nat) (h : Side) {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 30) :
    advance (s j) (visit j h i).form = (visit j h (i+1)).form := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact forward_sound (forwardCert h ⟨x, by omega⟩) j

private theorem queryCert (h : Side) : ∀ x : Fin 31, queryOK h (x.val + 1) = true := by
  cases h <;> decide +kernel

theorem eligible (j : Nat) (h : Side) {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 31) :
    (visit j h i).square? = (rootPoly h i).map (square j h i) := by
  have ok := queryCert h ⟨i-1, by omega⟩
  rw [show i-1+1 = i by omega] at ok
  by_cases even : i % 2 = 0
  · cases r : rootPoly h i with
    | none =>
      simp [queryOK, even, r] at ok
      have miss := nonsquare_sound ok j (eval j (row h i).q).sqrt
      simp [Visit.square?, visit, PForm.atIndex, formPoly, guard, even, miss]
    | some root =>
      simp [queryOK, even, r] at ok
      have sq := eq_sound ok.2 j
      simp only [eval_mul] at sq
      have positive := lt_sound ok.1 j
      have sqrt : (eval j (row h i).q).sqrt = eval j root := by
        have lo := PrefixFamily.le_sqrt_of_square_le (Nat.le_of_eq sq.symm)
        have hi : (eval j (row h i).q).sqrt < eval j root + 1 := by
          apply PrefixFamily.sqrt_lt_of_lt_square
          rw [sq]; exact Nat.mul_self_lt_mul_self_iff.mpr (Nat.lt_succ_self _)
        omega
      simp [Visit.square?, visit, PForm.atIndex, formPoly, guard, even, square, sqrt, ← sq,
        show eval j root ≠ 0 by simpa using (Nat.ne_zero_of_lt positive)]
  · have odd : i % 2 = 1 := by omega
    simp [queryOK, odd] at ok
    simp [Visit.square?, visit, even, ok, guard, failure]

def backRow (a : Attempt) (i : Nat) : Row := (backward a)[i]?.getD default
def backForm (a : Attempt) (i : Nat) : PForm :=
  ⟨if i = 0 then (inverse a).root else (backRow a (i-1)).q, (backRow a i).p, (backRow a i).q⟩
def source (j : Nat) (a : Attempt) := square j a.side a.index (inverse a).root
def checks : Attempt → Nat
  | .first20 => 11
  | .second20 => 12
  | .second22 => 9
def hit (j : Nat) (a : Attempt) : Symmetry :=
  let last := (backForm a (checks a - 1)).atIndex j
  ⟨checks a, last.p, last.p, last.q, eval j (factor a).divisor⟩

theorem inverseStart (j : Nat) (a : Attempt) :
    inverseRoot? (input j a.side) (source j a) = some ((backForm a 0).atIndex j) := by
  apply inverse_sound (n := input j a.side) (idx := a.index) (j := j) (g := backForm a 0)
    (r := (inverse a).root) (d := inputPoly a.side) (s := sqrtPoly) (quot := (inverse a).quotient)
    (rem := (inverse a).remainder) (f := formPoly a.side a.index) (radicand_eq j _)
    ((congrArg Nat.sqrt (radicand_eq j _)).trans (inputSqrt j _))
  · cases a <;> decide
  · cases a <;> decide +kernel

private theorem moreCert (a : Attempt) : ∀ u : Fin (checks a - 1),
    MoreOK (inputPoly a.side) sqrtPoly (backForm a u.val) (backForm a (u.val+1))
      (backRow a u.val).quotient := by cases a <;> decide +kernel

private theorem lastCheck (j : Nat) (a : Attempt) :
    let last := checks a - 1
    let n := input j a.side
    (∀ d, reverseStep n d (s j) ((backForm a last).atIndex j) =
      .symmetry (hit j a).p (hit j a).nextP (hit j a).q (hit j a).divisor) ∧
      proper n (hit j a).divisor = true := by
  apply hit_sound (n := inputPoly a.side) (s := sqrtPoly) (cofactor := (factor a).cofactor)
    (divisor := (factor a).divisor) (f := backForm a (checks a - 1)) (j := j)
    (halve := (factor a).halve) (b := (backRow a (checks a - 1)).quotient)
  cases a <;> decide +kernel

theorem threeReturns (j : Nat) (a : Attempt) :
    reverseSquare (input j a.side) (source j a) (checks a) = .returned (hit j a) ∧
    proper (input j a.side) (hit j a).divisor = true := by
  refine ⟨?_, (lastCheck j a).2⟩
  rw [reverseSquare, inverseStart]
  simp only [radicand_eq, inputSqrt]
  apply checkedReversal (input j a.side) (input j a.side) (s j) (checks a)
    (fun i => (backForm a i).atIndex j) (hit j a) (by cases a <;> decide) rfl
  · exact fun i hi => more_sound (moreCert a ⟨i, by omega⟩) _ j
  · exact (lastCheck j a).1 _

namespace Raw

/-- Position zero holds F₁ on the outward leg and the initializer on a return. -/
private def registers (rows : List Row) (first : Poly) (i : Nat) : PForm :=
  let row := rows[i]?.getD default
  ⟨if i = 0 then first else (rows[i-1]?.getD default).q, row.p, row.q⟩

def outwardForm (h : Side) := registers (outward h) [1]
def reverseForm (a : Attempt) := registers (backward a) (inverse a).root

/-- Before any sieve, all 31 forms have positive denominators, the stated
invariant and exact floor quotients. The first 30 give the next signed update. -/
theorem outwardCertificate (h : Side) :
    (∀ i : Fin 31, let f := outwardForm h i.val
      Valid (inputPoly h) f ∧ lt [0] f.q = true ∧
      FloorOK (add sqrtPoly f.p) f.q ((outward h)[i.val]?.getD default).quotient) ∧
    (∀ i : Fin 30, ForwardOK sqrtPoly (outwardForm h i.val) (outwardForm h (i.val+1))
      ((outward h)[i.val]?.getD default).quotient) := by cases h <;> decide +kernel

/-- The inverse roots, every strict comparison before symmetry, and the
proper-divisor guards also hold for the original polynomials in t = k - 1. -/
theorem returnCertificate (a : Attempt) :
    let n := inputPoly a.side
    let inv := inverse a
    let trace := backward a
    let f := factor a
    let endAt := checks a - 1
    InverseOK n sqrtPoly inv.root (outwardForm a.side (a.index-1)) (reverseForm a 0)
        inv.quotient inv.remainder ∧
      (∀ i : Fin endAt, MoreOK n sqrtPoly (reverseForm a i.val) (reverseForm a (i.val+1))
        (trace[i.val]?.getD default).quotient) ∧
      HitOK n sqrtPoly (reverseForm a endAt) (trace[endAt]?.getD default).quotient
        f.divisor f.cofactor f.halve := by cases a <;> decide +kernel

end Raw
end Return.DeadlineFamily
