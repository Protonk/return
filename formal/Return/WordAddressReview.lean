import Return.WordProbeWitness

/-! The three-row witness in `replay_word_address_review.py` uses the first three
    tails of the sixteen-input promise. The parameter keeps inputs integral
    and makes the first two fresh coefficients agree modulo 2^1728. Among the
    parameters in that residue class, choose the last before their difference
    exceeds 2^4096. This also makes the two registers agree at addresses 61–63.
    The third input supplies the collision at the most significant word. -/

namespace WordAddressReview
open Return Return.Serial Return.WordProbe

set_option maxRecDepth 30000
set_option exponentiation.threshold 10000

def t : Nat := 169472861987718162799430615784553671605811434743295562953205943292613322436019695806180646050582239019163395500007990060178966564851575136260354789869299419076004116716471418528650258096842448377584985111965873709700410258710477929614920914214689096630826887643610074397278971139399067015980004095105208833173772588337278691883140438163132955100125484270922313930945557036852869285715746950577364300361518368167045561530280558451048536013212228943486226037798179414965548863243899787217086000579970593477120855825129678582471691757177484332982491817796056152396817068704086700986377931457046678531630752483520

def s := 2364 + 36 * 13453520 * t * (90 + 414510056 * t)

def input (i : Nat) : Nat :=
  let (k, y) := Sixteen.tails[i]!
  ((s * y + k)^2 - 9) / y^2

def fresh (i : Nat) := (input i - (s-5)^2) / 9
def row (i : Nat) : Row := ⟨fresh i, if i = 0 then [2] else [0]⟩
def rows := [row 0, row 1, row 2]

private def limit : Nat := 214774099801926834877021964252741724518331658582480755529286536521819682138208300377008255163743210045658445783425485658935661223876820437912569427137186007479454378324913403222664033662373188874198227144410674398801188886216477150850980358643005536908619526620451647339354356745275964179924077101948706474493534136528073997606459603816728833524602376144441638469672710629023194138367633064232263705996867725487216004419083308372803067781711351157703598382759031806522799091269359985780324904243154210628605291461225249503908188042613593099397397037629075988162063397786471477699503343582293454939880317017533542120607

def before : PublicForm :=
  ⟨975, s, limit, 20, 1, (s-7, 9), some 3, ⟨[], []⟩⟩
def afterMasked : PublicForm :=
  {before with
    index := 21
    ordinal := 2
    query := (s-5, 0)
    root := none
    records := ⟨[(9, 8)], [9]⟩}

/-- Each row reaches the same ordinary handoff and the same masked paid view.
    The sample computes the full timely-source list. -/
theorem observations : ∀ i : Fin 3,
    input i.val % 4 = 3 ∧ (input i.val).log2 + 1 = 8197 ∧
    (fresh i.val).log2 + 1 = 4099 ∧
    sample (input i.val) 20 11 = some ⟨before, afterMasked, row i.val⟩ := by
  decide +kernel

def checks (i distance fuel : Nat) : Option Nat := do
  let n := input i
  let p ← prefixHandoff n 20
  let atSource ← forwardAt n distance p
  let square ← atSource.visit.square?
  let .returned hit := reverseSquare n square fuel | none
  guard (proper n hit.divisor)
  return hit.checks

/-- The immediate turn on row zero misses the deadline by one check. -/
theorem firstReturns :
    [checks 0 0 12, checks 0 2 9, checks 1 0 11, checks 2 0 11] =
    [some 12, some 9, some 9, some 10] := by decide +kernel

def readAt (j i : Nat) := word 64 j (fresh i)

/-- Rows zero and one agree jointly on both blocks. Row two covers the top word. -/
theorem collisions :
    (∀ j : Fin 27, readAt j 0 = readAt j 1) ∧
    (∀ j : Fin 3, readAt (61+j.val) 0 = readAt (61+j.val) 1) ∧
    [readAt 64 0, readAt 64 1, readAt 64 2] = [6, 7, 6] := by decide +kernel

theorem firstSeparatingWord :
    [readAt 27 0, readAt 27 1, readAt 27 2] =
    [0x2c0fc6bc172110a4, 0xfac85fdb671d0eb8, 0x6ff0c396f0ab44af] := by decide +kernel

private theorem isolates (j : Nat) :
    ReadsAt 64 j rows ↔ readAt j 0 ≠ readAt j 1 ∧ readAt j 0 ≠ readAt j 2 := by
  constructor
  · rintro ⟨decode, ok⟩
    have h0 : decode (readAt j 0) = 2 := List.mem_singleton.mp (ok (row 0) (by simp [rows]))
    have h1 : decode (readAt j 1) = 0 := List.mem_singleton.mp (ok (row 1) (by simp [rows]))
    have h2 : decode (readAt j 2) = 0 := List.mem_singleton.mp (ok (row 2) (by simp [rows]))
    exact ⟨fun eq => by rw [eq] at h0; omega, fun eq => by rw [eq] at h0; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => if v = readAt j 0 then 2 else 0, ?_⟩
    intro r hr
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · change (if readAt j 0 = readAt j 0 then 2 else 0) ∈ [2]
      simp
    · change (if readAt j 1 = readAt j 0 then 2 else 0) ∈ [0]
      simp [Ne.symm h1]
    · change (if readAt j 2 = readAt j 0 then 2 else 0) ∈ [0]
      simp [Ne.symm h2]

theorem addresses (j : Nat) : ReadsAt 64 j rows ↔ 27 ≤ j ∧ j ≤ 60 := by
  rw [isolates]
  by_cases h : j < 65
  · have table : ∀ k : Fin 65,
        (readAt k 0 ≠ readAt k 1 ∧ readAt k 0 ≠ readAt k 2) ↔ 27 ≤ k.val ∧ k.val ≤ 60 := by
      decide +kernel
    exact table ⟨j, h⟩
  · have zero (i : Nat) (small : fresh i < 2^(64*65)) : readAt j i = 0 :=
      word_outside (bound := 65) (by omega) small
    rw [zero 0 (by decide +kernel), zero 1 (by decide +kernel)]
    simp only [ne_self_iff_false, false_and, false_iff]
    omega

end WordAddressReview
