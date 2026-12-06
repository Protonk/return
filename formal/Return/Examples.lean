import Return.Records

namespace Return

structure FactorStop where
  index : Nat
  checks : Nat
  divisor : Nat
  deriving Repr, DecidableEq

/-- Start at F₁. Reaching Fⱼ costs j−1 advances. -/
def FactorStop.steps (stop : FactorStop) : Nat := stop.index - 1 + stop.checks

/-- Follow one policy to its first turn or period stop. A factor requires a
turn, a completed reversal, and a proper divisor of this input. -/
def factorStop? (n : Nat) (policy : Snapshot → Action) : Option FactorStop := do
  let s ← (snapshots n).find? (fun s => policy s != .skip)
  guard (policy s == .turn)
  let .returned hit := reverseSquare n s.square | none
  guard (proper n hit.divisor)
  return ⟨s.square.index, hit.checks, hit.divisor⟩

def extraSteps? (n : Nat) : Option Int := do
  let exact ← factorStop? n Snapshot.queueAction
  let literal ← factorStop? n Snapshot.listAction
  return (literal.steps : Int) - (exact.steps : Int)

theorem records259 : (snapshots 259).take 2 =
    [⟨⟨4, ⟨10, 13, 9⟩, 3⟩, 1, ⟨[(3, 1), (5, 2)], [3, 10]⟩⟩,
     ⟨⟨6, ⟨7, 14, 9⟩, 3⟩, 2, ⟨[(5, 2)], [3, 10]⟩⟩] := by decide +kernel

theorem delay259 :
    factorStop? 259 Snapshot.queueAction = some ⟨6, 4, 7⟩ ∧
    factorStop? 259 Snapshot.listAction = some ⟨10, 5, 7⟩ ∧
    extraSteps? 259 = some 5 := by decide +kernel

theorem records671 :
    let e : Square := ⟨4, ⟨19, 14, 25⟩, 5⟩
    (forward 671)[1]? = some ⟨2, ⟨46, 21, 5⟩⟩ ∧
    (snapshots 671).head? = some ⟨e, 1, ⟨[(5, 1)], [5]⟩⟩ ∧
    reverseSquare 671 e = .returned ⟨3, 11, 11, 22, 11⟩ := by
  decide +kernel

theorem delay671 :
    factorStop? 671 Snapshot.queueAction = some ⟨4, 3, 11⟩ ∧
    factorStop? 671 Snapshot.listAction = some ⟨10, 5, 11⟩ ∧
    extraSteps? 671 = some 8 := by decide +kernel

theorem calibration :
    let n := 22117019
    let e : Square := ⟨18, ⟨6314, 1737, 3025⟩, 55⟩
    (snapshots n).head? = some ⟨e, 1, ⟨[], []⟩⟩ ∧
    inverseRoot? n e = some ⟨55, 4652, 8653⟩ ∧
    reverseSquare n e = .returned ⟨8, 4451, 4451, 4451, 4451⟩ ∧
    4451 * 4969 = n := by decide +kernel

theorem normalized115 :
    let e : Square := ⟨4, ⟨11, 4, 9⟩, 3⟩
    (forward 115)[1]? = some ⟨2, ⟨15, 5, 6⟩⟩ ∧
    (snapshots 115 .normalizedKeys).head? = some ⟨e, 1, ⟨[(3, 2)], [3]⟩⟩ ∧
    reverseSquare 115 e = .returned ⟨1, 10, 10, 5, 5⟩ := by decide +kernel

end Return
