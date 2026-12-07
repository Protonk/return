import Return.WordProbe

namespace Return.WordProbe
open Serial

/-- The part of the second public view available before any word read.
    Q' is the single field stored in the word-addressable register. -/
def maskFresh (v : PublicForm) : PublicForm := { v with query := (v.query.1, 0) }

structure Sample where
  before : PublicForm
  afterMasked : PublicForm
  row : Row
  deriving DecidableEq, Repr

def sample (n prefixLength time : Nat) : Option Sample := do
  let p ← prefixHandoff n prefixLength
  let q ← p.next? n
  let next := publicForm n q
  return ⟨publicForm n p, maskFresh next, ⟨next.query.2, timely n p time⟩⟩

theorem sample_sound {n len time : Nat} {a : Sample} (got : sample n len time = some a) :
    ∃ p q, handoff? n = some p ∧ pay n (.forward p) .advance = some (.forward q) ∧
      publicForm n p = a.before ∧ maskFresh (publicForm n q) = a.afterMasked ∧
      (publicForm n q).query.2 = a.row.fresh ∧ timely n p time = a.row.wins := by
  obtain ⟨p, first, rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨q, step, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨p, q, prefixHandoff_sound first, by simp [pay, step], rfl, rfl, rfl, rfl⟩

namespace Sixteen

def parameter : Nat :=
  6069776442182132639820142318757287754907150814427664164733620344358872033219387305453097586212353241814394905835422633940218839992061671928822107428223210343090467121961322083663673843327900519663594485666189791356892258570850025851736219338944

def s := 2364 + 36 * 13453520 * parameter * (90 + 414510056 * parameter)

/-- The first pair supplies the input that turns at F₂₂. Each later pair supplies an F₂₀ win.
    All radicands in this table are 3 modulo 4. -/
def tails : List (Nat × Nat) := [
  (2000323, 13453520), (157349444, 163265317), (376705498, 1764193169),
  (866071838, 2796133141), (3700156934, 4189405177), (150625996, 567170297),
  (4723396436, 4876662781), (671487874, 695570957), (16766414, 27527917),
  (1661864078, 5799175453), (1097780780, 1662331897), (746694370, 952293821),
  (3869507174, 7955373697), (8887251656, 10862460541), (410180714, 700401829),
  (1326535076, 3035118313)]

def input (tail : Nat × Nat) : Nat :=
  let (k, y) := tail
  ((s*y + k)^2 - 9) / y^2

def fresh (n : Nat) : Nat := (n - (s-5)^2) / 9

def row (i : Nat) : Row :=
  ⟨fresh (input tails[i]!), if i = 0 then [2] else [0]⟩

def rows := (List.range tails.length).map row

/-- A closed cutoff witness keeps replay of the public-view equality short. -/
private def limit : Nat :=
  7692268579633032530625460985447636084486153374705348854445512153965147516749524412519008074045460442168669610040821182851493552455760920941309071246203701941398962124135995715144788879231141822970817117025606469146563550595996027570270257434216386849877

def before : PublicForm :=
  ⟨620, s, limit, 20, 1, (s-7, 9), some 3, ⟨[], []⟩⟩

def afterMasked : PublicForm :=
  {before with
    index := 21
    ordinal := 2
    query := (s-5, 0)
    root := none
    records := ⟨[(9, (s-7) % 9)], [9]⟩}

theorem tailIdentity : (tails.map input).Nodup ∧ ∀ pair ∈ tails,
    input pair * pair.2^2 + 9 = (s*pair.2 + pair.1)^2 := by decide +kernel

set_option maxRecDepth 12000 in
/-- Each row is a full public observation on an ordinary, legally probed input. -/
theorem observations : ∀ i : Fin 16,
    let n := input tails[i.val]!
    n % 4 = 3 ∧ n.log2 + 1 = 3355 ∧ (row i.val).fresh.log2 + 1 = 1678 ∧
      sample n 20 11 = some ⟨before, afterMasked, row i.val⟩ := by
  decide +kernel

private theorem inRows {i : Nat} (hi : i < 16) : row i ∈ rows :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- For each in-range two-bit address, some immediate-turn row agrees with the late-turn row. -/
theorem collisions : ∀ j : Fin 839, ∃ i : Fin 15,
    word 2 j.val (row (i.val+1)).fresh = word 2 j.val (row 0).fresh := by decide +kernel

set_option exponentiation.threshold 1700 in
theorem noSingleAddress : ¬ OneRead 2 rows := by
  rintro ⟨j, decode, wins⟩
  have late := wins (row 0) (inRows (by decide))
  change decode (word 2 j (row 0).fresh) ∈ [2] at late
  obtain ⟨i, same⟩ : ∃ i : Fin 15, word 2 j (row (i.val+1)).fresh = word 2 j (row 0).fresh := by
    by_cases h : j < 839
    · exact collisions ⟨j, h⟩
    · refine ⟨0, ?_⟩
      change word 2 j (row 1).fresh = word 2 j (row 0).fresh
      rw [word_outside (j := j) (bound := 839) (by omega) (by decide +kernel : (row 1).fresh < 2^(2*839)),
        word_outside (j := j) (bound := 839) (by omega) (by decide +kernel : (row 0).fresh < 2^(2*839))]
  have early := wins (row (i.val+1)) (inRows (by omega))
  change decode (word 2 j (row (i.val+1)).fresh) ∈ [0] at early
  simp_all

def twoWords (q : Nat) : Nat :=
  if word 2 1 q = 3 ∧ word 2 130 q = 0 then 2 else 0

theorem twoReads : ∀ r ∈ rows, twoWords r.fresh ∈ r.wins := by decide +kernel

/-- A 256-bit suffix collision and opposite required source distances. -/
theorem fourLowWords : (row 0).wins = [2] ∧ (row 1).wins = [0] ∧
    ∀ j : Fin 4, word 64 j.val (row 0).fresh = word 64 j.val (row 1).fresh := by decide +kernel

def machineWord (v : Nat) : Nat := if v = 0x63046e05567035c4 then 2 else 0

theorem addressFour : ∀ r ∈ rows, machineWord (word 64 4 r.fresh) ∈ r.wins := by decide +kernel

theorem noConstant : ¬ ∃ d, ∀ r ∈ rows, d ∈ r.wins :=
  fun ⟨d, wins⟩ => noSingleAddress ⟨0, fun _ => d, wins⟩

private theorem machineConflict {j : Nat}
    (eq : word 64 j (row 0).fresh = word 64 j (row 1).fresh) : ¬ ReadsAt 64 j rows := by
  rintro ⟨decode, wins⟩
  have late := wins (row 0) (inRows (by decide))
  have early := wins (row 1) (inRows (by decide))
  change decode (word 64 j (row 0).fresh) ∈ [2] at late
  change decode (word 64 j (row 1).fresh) ∈ [0] at early
  simp_all

set_option exponentiation.threshold 1800 in
theorem machineAddresses (j : Nat) : ReadsAt 64 j rows ↔ 4 ≤ j ∧ j < 27 := by
  constructor
  · intro reads
    by_cases lo : j < 4
    · exact False.elim (machineConflict (fourLowWords.2.2 ⟨j, lo⟩) reads)
    by_cases hi : j < 27
    · exact ⟨by omega, hi⟩
    apply False.elim
    apply machineConflict (j := j) _ reads
    rw [word_outside (j := j) (bound := 27) (by omega) (by decide +kernel : (row 0).fresh < 2^(64*27)),
      word_outside (j := j) (bound := 27) (by omega) (by decide +kernel : (row 1).fresh < 2^(64*27))]
  · rintro ⟨lo, hi⟩
    refine ⟨fun v => if v = word 64 j (row 0).fresh then 2 else 0, ?_⟩
    have table : ∀ k : Fin 23, ∀ r ∈ rows,
        (if word 64 (k.val+4) r.fresh = word 64 (k.val+4) (row 0).fresh then 2 else 0) ∈ r.wins := by
      decide +kernel
    simpa [Nat.sub_add_cancel lo] using table ⟨j-4, by omega⟩

end Sixteen

/-- The original eleven-tick pair has just one occupied machine word. -/
def smallRows : List Row := [⟨3114, [0]⟩, ⟨2702, [2]⟩]

def smallBefore : PublicForm := ⟨682, 2364, 137, 20, 1, (2357, 9), some 3, ⟨[], []⟩⟩

def smallAfter : PublicForm := {smallBefore with
  index := 21
  ordinal := 2
  query := (2359, 0)
  root := none
  records := ⟨[(9, 2357 % 9)], [9]⟩}

theorem smallObservations :
    sample 5592907 20 11 = some ⟨smallBefore, smallAfter, smallRows[0]⟩ ∧
    sample 5589199 20 11 = some ⟨smallBefore, smallAfter, smallRows[1]⟩ := by decide +kernel

/-- Even allowing a separate arbitrary decoder for each public handoff, no single
    globally fixed 64-bit address succeeds on both promises. -/
theorem fixedAddressFails (j : Nat) : ¬ (ReadsAt 64 j Sixteen.rows ∧ ReadsAt 64 j smallRows) := by
  rintro ⟨large, ⟨small, hsmall⟩⟩
  cases j with
  | zero => have := (Sixteen.machineAddresses 0).mp large; omega
  | succ j =>
    have first := hsmall ⟨3114, [0]⟩ (by decide)
    have second := hsmall ⟨2702, [2]⟩ (by decide)
    change small (word 64 (j+1) 3114) ∈ [0] at first
    change small (word 64 (j+1) 2702) ∈ [2] at second
    rw [word_outside (bound := 1) (by omega) (by decide)] at first second
    simp_all

def machineAddress (v : PublicForm) := if v.sqrt = 2364 then 0 else 4

def decodeMachine (v : PublicForm) (read : Nat) : Nat :=
  if v.sqrt = 2364 then (if read = 2702 then 2 else 0) else Sixteen.machineWord read

theorem publicAddressWins :
    ∀ room ∈ [(smallBefore, smallRows), (Sixteen.before, Sixteen.rows)], ∀ r ∈ room.2,
      decodeMachine room.1 (word 64 (machineAddress room.1) r.fresh) ∈ r.wins := by decide +kernel

end Return.WordProbe
