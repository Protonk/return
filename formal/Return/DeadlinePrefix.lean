import Return.FamilyDeadline
import Return.PrefixGame

namespace Return.DeadlineFamily
open Certificate Poly PrefixGame Serial
set_option exponentiation.threshold 512

def k (j : Nat) := 1 + 101343*j
def shiftScale : Nat := 44439404489847360
def slope : Nat := 38033375576910728
def w (j : Nat) := k j * (90 + slope * k j)
def shift (j : Nat) := shiftScale * w j

def seed : Side → Nat × Nat × Nat
  | .first => (5592907, 11500705157134, 4863015689)
  | .second => (5589199, 31806121603, 13453520)

private def wPoly := mul [1, 101343] (add [90] (scale slope [1, 101343]))
private theorem evalW (j : Nat) : eval j wPoly = w j := by
  simp [wPoly, w, k, eval, Nat.mul_comm j 101343]

/-- The two original norm-nine convergents, the common quadratic shift
and the restored root at F₂₂. -/
theorem progression (j : Nat) (h : Side) :
    let (n, x, y) := seed h
    s j = 2364 + shift j ∧
    input j h = n + (2*x*shiftScale / y)*w j + shift j * shift j ∧
    (x + y*shift j)*(x + y*shift j) = input j h*y*y + 9 ∧
    eval j (inverse .second22).root = 45 + slope*k j := by
  let t := scale shiftScale wPoly
  let origin := seed h
  have sq : eq sqrtPoly (add [2364] t) = true := by decide +kernel
  have nEq : eq (inputPoly h) (add (add [origin.1] (scale (2*origin.2.1*shiftScale/origin.2.2) wPoly))
      (mul t t)) = true := by cases h <;> decide +kernel
  let xy := add [origin.2.1] (scale origin.2.2 t)
  have norm : eq (mul xy xy) (add (scale (origin.2.2*origin.2.2) (inputPoly h)) [9]) = true := by
    cases h <;> decide +kernel
  have restored : eq (inverse .second22).root (add [45] (scale slope [1,101343])) = true := by decide +kernel
  have a := eq_sound sq j
  have b := eq_sound nEq j
  have c := eq_sound norm j
  have d := eq_sound restored j
  simp only [t, xy, eval_add, eval_mul, eval_scale, eval_const, evalW] at a b c
  change s j = _ ∧ input j h = _ ∧ _ ∧ _
  refine ⟨a, b, ?_, ?_⟩
  · exact c.trans (congrArg (·+9) (show origin.2.2*origin.2.2*eval j (inputPoly h) =
        eval j (inputPoly h)*origin.2.2*origin.2.2 by ac_rfl))
  · simpa [eval, k, Nat.mul_comm j 101343] using d

theorem ordered (j : Nat) : input j .second ≤ input j .first :=
  le_sound (by decide +kernel : le (inputPoly .second) (inputPoly .first) = true) j

private theorem polynomialBounds (f g : Poly) (a b j : Nat)
    (growth : le [0,0,0,0,a] (mul f f) = true)
    (spacing : le (compose g [1,1]) (add (mul f f) (scale b (mul [1,1] (mul [1,1] [1,1])))) = true) :
    a*j^4 ≤ eval j f * eval j f ∧ eval (j+1) g ≤ eval j f * eval j f + b*(j+1)^3 := by
  constructor
  · have low := le_sound growth j
    have four (v c : Nat) : v*(v*(v*(v*c))) = c*v^4 := by grind
    simpa only [eval_mul, eval, Nat.mul_zero, Nat.add_zero, Nat.zero_add, four] using low
  · have gap := le_sound spacing j
    simp only [eval_compose, eval_add, eval_scale, eval_mul] at gap
    have unit : eval j [1,1] = j+1 := by simp [eval, Nat.add_comm]
    rw [unit] at gap
    have cube (v : Nat) : v*(v*v) = v^3 := by grind
    simpa only [cube] using gap

/-- Explicit quartic growth below and cubic spacing above. These bounds
also cover the separation of the two members of the adjacent pairs. -/
theorem growthAndSpacing (j : Nat) :
    2^284 * j^4 ≤ s j * s j ∧
    input (j+1) .first ≤ s j * s j + 2^292 * (j+1)^3 :=
  polynomialBounds sqrtPoly (inputPoly .first) (2^284) (2^292) j (by decide +kernel) (by decide +kernel)

private theorem quadraticLower (f : Poly) (a j : Nat)
    (ok : le (mul (scale a [1,1]) (scale a [1,1])) f = true) :
    (a*(j+1))*(a*(j+1)) ≤ eval j f := by
  have one : eval j [1,1] = j+1 := by simp [eval, Nat.add_comm]
  simpa only [eval_mul, eval_scale, one] using le_sound ok j

/-- Integer form of the O(Y^(3/4)) bound, measured from the smaller input
of one pair to the larger input of the next. -/
theorem gapAtInputSize (j : Nat) :
    let y := input j .second
    input (j+1) .first ≤ y + 2^127 * (y.sqrt * y.sqrt.sqrt) := by
  let z := 2^55 * (j+1)
  have sq : z*z ≤ s j := quadraticLower sqrtPoly (2^55) j (by decide +kernel)
  have cube := Nat.mul_le_mul sq (PrefixFamily.le_sqrt_of_square_le sq)
  have scaled := Nat.mul_le_mul_left (2^127) cube
  have expand (x : Nat) : 2^127 * (((2^55*x)*(2^55*x))*(2^55*x)) = 2^292*x^3 := by
    have regroup (a b x : Nat) : a*(((b*x)*(b*x))*(b*x)) = (a*b*b*b)*x^3 := by grind
    rw [regroup, show 2^127*2^55*2^55*2^55 = 2^292 by decide]
  change 2^127 * ((z*z)*z) ≤ _ at scaled
  rw [show 2^127*((z*z)*z) = 2^292*(j+1)^3 from expand _] at scaled
  have base := Nat.sqrt_le (input j .second)
  rw [inputSqrt] at base
  dsimp only
  rw [inputSqrt]
  exact Nat.le_trans (growthAndSpacing j).2 (Nat.add_le_add base scaled)

private theorem crossing {f : Nat → Nat} {y limit : Nat} (start : f 0 < y) (reach : y ≤ f limit) :
    ∃ i, i < limit ∧ f i < y ∧ y ≤ f (i+1) := by
  induction limit with
  | zero => omega
  | succ l ih =>
    by_cases earlier : y ≤ f l
    · obtain ⟨i, hi, below, above⟩ := ih earlier
      exact ⟨i, by omega, below, above⟩
    · exact ⟨l, by omega, by omega, reach⟩

def extra (p : BinaryPrefix) := 3*p.length + 360

/-- Append enough zero digits to a short prefix to fix the public ten bits. -/
def padded (p : BinaryPrefix) : BinaryPrefix :=
  p.append (10-p.length) (p.value * 2^(10-p.length)) (by
    refine ⟨Nat.le_refl _, ?_⟩
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _))

theorem fillsPrefix (p : BinaryPrefix) :
    ∃ i, (s i ≤ (p.value * 2^(extra p)).sqrt ∧ (p.value * 2^(extra p)).sqrt < s (i+1)) ∧
      ∀ h, p.Contains (extra p) (input (i+1) h) ∧
        (padded p).Contains (extra p - (10-p.length)) (input (i+1) h) := by
  let y := p.value * 2^(extra p)
  let limit := 2^(p.length+19)
  have len := p.nonempty
  have aPos := Nat.le_trans (Nat.one_le_pow _ _ (by decide : 0 < 2)) p.leading
  have initial : s 0 * s 0 < y+1 := by
    have small : s 0 * s 0 < 2^360 := by decide +kernel
    have e : 360 ≤ extra p := by simp [extra]
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) e
    have mul := Nat.mul_le_mul_right (2^(extra p)) aPos
    dsimp [y]; omega
  have reach : y+1 ≤ s limit * s limit := by
    apply Nat.le_trans _ (growthAndSpacing limit).1
    calc y+1 ≤ 2^p.length * 2^(extra p) := Nat.mul_lt_mul_of_pos_right p.fits (Nat.two_pow_pos _)
         _ = 2^284 * limit^4 := by
           unfold limit extra
           rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
           congr 1; omega
  obtain ⟨i, guard, below, above⟩ := crossing (f := fun j => s j * s j) initial reach
  let pad := 10-p.length
  let suffix := extra p - pad
  have splitLength : pad + suffix = extra p := by dsimp [pad, suffix, extra]; omega
  have width : 2^292 * limit^3 < 2^suffix := by
    unfold limit; rw [← Nat.pow_mul, ← Nat.pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    dsimp [suffix, pad, extra]; omega
  have stepBound := Nat.mul_le_mul_left (2^292) (Nat.pow_le_pow_left (show i+1 ≤ limit by omega) 3)
  have spacing := (growthAndSpacing i).2
  have fit : input (i+1) .first < y + 2^suffix := by omega
  refine ⟨i, ⟨PrefixFamily.le_sqrt_of_square_le (by omega), PrefixFamily.sqrt_lt_of_lt_square (by omega)⟩,
    fun h => ?_⟩
  have sq := Nat.sqrt_le (input (i+1) h)
  rw [inputSqrt] at sq
  have lower : y ≤ input (i+1) h := by omega
  have upper : input (i+1) h < y + 2^suffix := by cases h <;> have := ordered (i+1) <;> omega
  have small : 2^suffix ≤ 2^(extra p) := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · refine ⟨lower, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    change _ < y + _; omega
  · have left : (padded p).value * 2^suffix = y := by
      change (p.value * 2^pad) * 2^suffix = _
      rw [Nat.mul_assoc, ← Nat.pow_add, splitLength]
    change (padded p).value * 2^suffix ≤ _ ∧ _ < ((padded p).value+1) * 2^suffix
    rw [Nat.add_mul, Nat.one_mul, left]
    exact ⟨lower, upper⟩

theorem leadingTen (p : BinaryPrefix) {added n : Nat} (long : 10 ≤ p.length)
    (within : p.Contains added n) :
    n >>> (n.log2+1-10) = p.value >>> (p.length-10) := by
  let word := p.append added n within
  have low := word.leading
  have high := word.fits
  change 2^(p.length+added-1) ≤ n at low
  change n < 2^(p.length+added) at high
  have pos : n ≠ 0 := by have := Nat.two_pow_pos (p.length+added-1); omega
  have len := (Nat.log2_eq_iff pos).mpr (And.intro low
    (show n < 2^(p.length+added-1+1) by rwa [show p.length+added-1+1=p.length+added by omega]))
  rw [show n.log2+1-10 = added + (p.length-10) by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow n added,
    (contains_iff_digits p added n).mp within]

def WinsFor {M : Type v} (p : BinaryPrefix) (j time : Nat) (send : Side → M)
    (rule : BinaryPrefix → Controller M) : Prop :=
  ∀ h, WinsOn (input j h) time (rule p (send h))

private theorem moreTime {n a b : Nat} {rule : List View → Command} (win : WinsOn n a rule) (le : a ≤ b) :
    WinsOn n b rule := by
  obtain ⟨i, s, e, hit, ran, endAt, proper, bound⟩ := win
  exact ⟨i, s, e, hit, ran, endAt, proper, Nat.le_trans bound le⟩

private theorem optimum (p : BinaryPrefix) (j : Nat)
    (same : observe (input j .first) (.forward (start j .first)) =
      observe (input j .second) (.forward (start j .second))) (time : Nat) :
    ((∃ rule : BinaryPrefix → Controller Unit, WinsFor p j time (fun _ => ()) rule) ↔ 12 ≤ time) ∧
    ((∃ send : Side → Bool, ∃ rule : BinaryPrefix → Controller Bool, WinsFor p j time send rule) ↔ 11 ≤ time) := by
  constructor <;> constructor
  · rintro ⟨rule, wins⟩
    apply Nat.le_of_not_lt; intro early
    exact separation j (fun _ => ()) (rule p) same (fun h => moreTime (wins h) (by omega)) rfl
  · intro le
    refine ⟨fun _ => withoutAdvice (fun _ => 11), fun h => moreTime ?_ le⟩
    exact oneExtraTick (fun _ => 11) (fun _ => departure j h) registered (inputOdd j h) (registeredWins j h)
  · rintro ⟨send, rule, wins⟩
    apply Nat.le_of_not_lt; intro early
    obtain ⟨i, sess, e, hit, ran, finish, _, bound⟩ := wins .first
    rw [forcedEleven j .first ran finish (by omega)] at bound
    change 11 ≤ time at bound
    omega
  · exact fun le => ⟨departure j, fun _ => registered, fun h => moreTime (registeredWins j h) le⟩

def immediate : Side → Attempt
  | .first => .first20
  | .second => .second20

/-- After any prescribed leading-one word, advice attains its largest
possible advantage under the Serial clock. Even a controller and sender
chosen for this particular prefix must distinguish the two histories. -/
theorem prefixDeadline (p : BinaryPrefix) :
    ∃ j, (∀ h, p.Contains (3*p.length+360) (input j h) ∧
        handoff? (input j h) = some (start j h) ∧
        reverseSquare (input j h) (source j (immediate h)) (checks (immediate h)) =
          .returned (hit j (immediate h)) ∧ proper (input j h) (hit j (immediate h)).divisor = true) ∧
      observe (input j .first) (.forward (start j .first)) =
        observe (input j .second) (.forward (start j .second)) ∧
      WinsFor p j 11 (departure j) (fun _ => registered) ∧
      (∀ {M : Type v} (send : Side → M) (rule : BinaryPrefix → Controller M),
        WinsFor p j 11 send rule → send .first ≠ send .second) ∧
      ∀ time, ((∃ rule : BinaryPrefix → Controller Unit, WinsFor p j time (fun _ => ()) rule) ↔ 12 ≤ time) ∧
        ((∃ send : Side → Bool, ∃ rule : BinaryPrefix → Controller Bool, WinsFor p j time send rule) ↔
          11 ≤ time) := by
  obtain ⟨i, _, inside⟩ := fillsPrefix p
  have long : 10 ≤ (padded p).length := by change 10 ≤ p.length + (10-p.length); omega
  have same := samePublic (i+1) (fun h =>
    (leadingTen (padded p) long (inside h).2).trans (leadingTen (padded p) long (inside .first).2).symm)
  refine ⟨i+1, fun h => ⟨(inside h).1, ordinaryHandoff _ _, ?_⟩,
    same, registeredWins _, fun send rule win => separation _ send (rule p) same win, optimum p _ same⟩
  cases h with
  | first => exact threeReturns _ .first20
  | second => exact threeReturns _ .second20

/-- The grid crossing and the two inputs printed by the supplied checker. -/
theorem example101 :
    k 2113486 = 214187011699 ∧
    s 2113485 ≤ (5 * 2^369).sqrt ∧ (5 * 2^369).sqrt < s 2113486 ∧
    input 2113486 .first =
      6012273546923129720948750350722391225622321259216842213135655486436189015757030935853682139314135997634712539467 ∧
    input 2113486 .second =
      6012273546923129720948750350722391225622321259216842213014061445158104230241411702420640448662773785072642694303 ∧
    (input 2113486 .first).log2 + 1 = 372 ∧ (input 2113486 .second).log2 + 1 = 372 := by decide +kernel

/-- The strictly increasing quadratic used by the checker's binary search. -/
theorem squareRootGrid (j : Nat) :
    let a := shiftScale*slope*101343^2
    let b := shiftScale*101343*(90+2*slope)
    let c := 2364+shiftScale*(90+slope)
    s j = (a*j+b)*j+c ∧ a+b < 2^144 ∧ c < 2^111 ∧ s j < s (j+1) := by
  dsimp only
  have coeff : eq sqrtPoly
      [2364+shiftScale*(90+slope), shiftScale*101343*(90+2*slope), shiftScale*slope*101343^2] = true :=
    by decide +kernel
  have rising : lt sqrtPoly (compose sqrtPoly [1,1]) = true := by decide +kernel
  have unit : eval j [1,1] = j+1 := by simp [eval, Nat.add_comm]
  refine ⟨?_, by decide +kernel, by decide +kernel, by simpa only [s, eval_compose, unit] using lt_sound rising j⟩
  have horner (a b c : Nat) : eval j [c,b,a] = (a*j+b)*j+c := by simp [eval]; ac_rfl
  exact (eq_sound coeff j).trans (horner _ _ _)

/-- The inverse-root registers computed at F₂₀ encode the departure bit on every lift. -/
theorem initializerRevealsBit (j : Nat) (h : Side) :
    (inverseRoot? (input j h) (source j (immediate h))).map (fun f => decide (f.q > s j)) =
      some (departure j h) := by
  have init : inverseRoot? (input j h) (source j (immediate h)) =
      some ((backForm (immediate h) 0).atIndex j) := by
    cases h with
    | first => exact inverseStart j .first20
    | second => exact inverseStart j .second20
  rw [init, Option.map_some, departure, sendBit]
  apply congrArg some
  cases h with
  | first => exact decide_eq_true (lt_sound
      (by decide +kernel : lt sqrtPoly (backForm .first20 0).q = true) j)
  | second => exact decide_eq_false (Nat.not_lt.mpr (le_sound
      (by decide +kernel : le (backForm .second20 0).q sqrtPoly = true) j))

/-- The first grid crossing for the binary word 10. Both completions have the proper divisor 7. -/
theorem example10 (h : Side) :
    s 999405 ≤ (0b10 * 2^366).sqrt ∧ (0b10 * 2^366).sqrt < s 999406 ∧
    k 999406 = 101282802259 ∧ input 999406 h / 2^366 = 0b10 ∧
    proper (input 999406 h) 7 = true := by cases h <;> decide +kernel

theorem example10Separation {M : Type v} (send : Side → M) (rule : Controller M)
    (wins : ∀ h, WinsOn (input 999406 h) 11 (rule (send h))) : send .first ≠ send .second := by
  apply separation 999406 send rule _ wins
  apply samePublic
  intro h
  cases h <;> decide +kernel

end Return.DeadlineFamily
