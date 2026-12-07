import Return.WordAddressReview

namespace WordAddressCloseout
open Return.WordProbe

def Two (a b : Nat) (xs : List Row) :=
  ∃ f : Nat → Nat → Nat, ∀ r ∈ xs, f (word 64 a r.fresh) (word 64 b r.fresh) ∈ r.wins

def Three (a b c : Nat) (xs : List Row) :=
  ∃ f : Nat → Nat → Nat → Nat, ∀ r ∈ xs,
    f (word 64 a r.fresh) (word 64 b r.fresh) (word 64 c r.fresh) ∈ r.wins

private def differs (j : Nat) (r s : Row) := word 64 j r.fresh ≠ word 64 j s.fresh

private theorem mustDistinguish {a b : Nat} {xs : List Row} {r s : Row}
    (pair : Two a b xs) (hr : r ∈ xs) (hs : s ∈ xs)
    (disjoint : ∀ d ∈ r.wins, d ∉ s.wins) : differs a r s ∨ differs b r s := by
  obtain ⟨f, good⟩ := pair
  by_cases ha : word 64 a r.fresh = word 64 a s.fresh
  · right
    intro hb
    have left := good r hr
    have right := good s hs
    rw [← ha, ← hb] at right
    exact disjoint _ left right
  · exact Or.inl ha

private abbrev sm0 : Row := ⟨3114, [0]⟩
private abbrev sm1 : Row := ⟨2702, [2]⟩

private theorem smallNeeds {j : Nat} (h : differs j sm0 sm1) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    change word 64 (j+1) 3114 ≠ word 64 (j+1) 2702 at h
    rw [word_outside (bound := 1) (by omega) (by decide),
        word_outside (bound := 1) (by omega) (by decide)] at h
    contradiction

set_option exponentiation.threshold 1800 in
private theorem mediumNeeds {j : Nat} (h : differs j (Sixteen.row 0) (Sixteen.row 1)) :
    4 ≤ j ∧ j < 27 := by
  by_cases low : j < 4
  · exact False.elim (h (Sixteen.fourLowWords.2.2 ⟨j, low⟩))
  by_cases high : 27 ≤ j
  · apply False.elim
    apply h
    rw [word_outside (bound := 27) high (by decide +kernel : (Sixteen.row 0).fresh < 2^(64*27)),
        word_outside (bound := 27) high (by decide +kernel : (Sixteen.row 1).fresh < 2^(64*27))]
  · omega

private theorem largeNeeds {j : Nat} (h : differs j (WordAddressReview.row 0) (WordAddressReview.row 1)) : 27 ≤ j := by
  by_cases low : j < 27
  · exact False.elim (h (WordAddressReview.collisions.1 ⟨j, low⟩))
  · omega

theorem noFixedPair (a b : Nat) :
    ¬ (Two a b smallRows ∧ Two a b Sixteen.rows ∧ Two a b WordAddressReview.rows) := by
  rintro ⟨sm, med, big⟩
  have h1 := (mustDistinguish (r := sm0) (s := sm1) sm (by decide) (by decide)
    (by simp)).imp smallNeeds smallNeeds
  have h2 := (mustDistinguish (r := Sixteen.row 0) (s := Sixteen.row 1) med
    (by decide +kernel) (by decide +kernel) (by simp [Sixteen.row])).imp mediumNeeds mediumNeeds
  have h3 := (mustDistinguish (r := WordAddressReview.row 0) (s := WordAddressReview.row 1) big
    (by decide +kernel) (by decide +kernel) (by simp [WordAddressReview.row])).imp largeNeeds largeNeeds
  omega

theorem fixedTriple :
    Three 0 4 27 smallRows ∧ Three 0 4 27 Sixteen.rows ∧ Three 0 4 27 WordAddressReview.rows := by
  refine ⟨⟨fun x _ _ => if x = 2702 then 2 else 0, by decide +kernel⟩,
    ⟨fun _ x _ => Sixteen.machineWord x, Sixteen.addressFour⟩, ?_⟩
  obtain ⟨f, good⟩ := (WordAddressReview.addresses 27).mpr (by decide)
  exact ⟨fun _ _ x => f x, good⟩

set_option exponentiation.threshold 2000 in
theorem firstDifferentBit :
    (WordAddressReview.fresh 0) % 2^1730 = (WordAddressReview.fresh 1) % 2^1730 ∧
    (WordAddressReview.fresh 0) % 2^1731 ≠ (WordAddressReview.fresh 1) % 2^1731 := by decide +kernel

end WordAddressCloseout
