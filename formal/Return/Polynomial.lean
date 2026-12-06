import Std

namespace Return.Certificate

/-- Natural coefficients in ascending degree, evaluated at a nonnegative
progression index. Coefficientwise comparison witnesses a uniform bound. -/
abbrev Poly := List Nat

namespace Poly

def eval (j : Nat) : Poly → Nat
  | [] => 0
  | a :: f => a + j * eval j f

def add : Poly → Poly → Poly
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: add f g

def scale (c : Nat) (f : Poly) : Poly := f.map (c * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: f, g => add (scale a g) (0 :: mul f g)

def le : Poly → Poly → Bool
  | [], _ => true
  | a :: f, [] => a == 0 && le f []
  | a :: f, b :: g => a ≤ b && le f g

def eq (f g : Poly) : Bool := le f g && le g f
def lt (f g : Poly) : Bool := le (add [1] f) g

@[simp] theorem eval_add (j : Nat) (f g : Poly) : eval j (add f g) = eval j f + eval j g := by
  induction f generalizing g with
  | nil => simp [add, eval]
  | cons a f ih => cases g <;> simp [add, eval, ih, Nat.mul_add] <;> omega

@[simp] theorem eval_scale (j c : Nat) (f : Poly) : eval j (scale c f) = c * eval j f := by
  induction f with
  | nil => simp [scale, eval]
  | cons a f ih =>
    change c * a + j * eval j (scale c f) = c * (a + j * eval j f)
    rw [ih]; grind

@[simp] theorem eval_mul (j : Nat) (f g : Poly) : eval j (mul f g) = eval j f * eval j g := by
  induction f with
  | nil => simp [mul, eval]
  | cons a f ih => simp [mul, eval, ih]; grind

@[simp] theorem eval_const (j a : Nat) : eval j [a] = a := by simp [eval]

def compose : Poly → Poly → Poly
  | [], _ => []
  | a :: f, g => add [a] (mul g (compose f g))

@[simp] theorem eval_compose (j : Nat) (f g : Poly) :
    eval j (compose f g) = eval (eval j g) f := by
  induction f with
  | nil => rfl
  | cons a f ih => simp [compose, ih, eval]

/-- Substitute t = m*j without changing the coefficient layout. -/
def dilate (m : Nat) : Poly → Poly
  | [] => []
  | a :: f => a :: scale m (dilate m f)

theorem eval_dilate (m j : Nat) (f : Poly) : eval j (dilate m f) = eval (m*j) f := by
  induction f with
  | nil => rfl
  | cons a f ih => simp [dilate, eval, ih]; ac_rfl

theorem le_sound {f g : Poly} (ok : le f g = true) (j : Nat) : eval j f ≤ eval j g := by
  induction f generalizing g with
  | nil => simp [eval]
  | cons a f ih =>
    cases g with
    | nil =>
      simp [le] at ok
      have bound := ih ok.2
      simp [eval] at bound
      simp [eval, ok.1, bound]
    | cons b g =>
      simp [le] at ok
      exact Nat.add_le_add ok.1 (Nat.mul_le_mul_left j (ih ok.2))

theorem eq_sound {f g : Poly} (ok : eq f g = true) (j : Nat) : eval j f = eval j g :=
  Nat.le_antisymm (le_sound (Bool.and_eq_true_iff.mp ok).1 j) (le_sound (Bool.and_eq_true_iff.mp ok).2 j)

theorem lt_sound {f g : Poly} (ok : lt f g = true) (j : Nat) : eval j f < eval j g := by
  have h := le_sound ok j
  simp at h
  omega

/-- Check a fixed residue by divisibility of all nonconstant coefficients. -/
def residue (m a : Nat) : Poly → Bool
  | [] => a == 0
  | b :: f => b % m == a && f.all (fun c => c % m == 0)

theorem residue_sound {m a : Nat} {f : Poly} (ok : residue m a f = true) (j : Nat) :
    eval j f % m = a := by
  have zero (g : Poly) (all : ∀ c ∈ g, c % m = 0) : eval j g % m = 0 := by
    induction g with
    | nil => simp [eval]
    | cons b g ih =>
      rw [eval, Nat.add_mod, all b List.mem_cons_self, Nat.mul_mod, ih (fun c h => all c (.tail _ h))]
      simp
  cases f with
  | nil => simp [residue] at ok; simp [eval, ok]
  | cons b f =>
    simp [residue] at ok
    rw [eval, Nat.add_mod, Nat.mul_mod, zero _ ok.2]
    simpa using ok.1

def nonsquare (m : Nat) (f : Poly) : Bool :=
  let a := f.headD 0 % m
  0 < m && residue m a f && (List.range m).all (fun x => x * x % m != a)

theorem nonsquare_sound {m : Nat} {f : Poly} (ok : nonsquare m f = true) (j r : Nat) :
    r * r ≠ eval j f := by
  simp [nonsquare] at ok
  intro square
  have bad := ok.2 (r % m) (Nat.mod_lt _ ok.1.1)
  have hit := (congrArg (· % m) square).trans (residue_sound ok.1.2 j)
  rw [Nat.mul_mod] at hit
  exact bad hit

end Poly
end Return.Certificate
