import Orbit12Reverse

/-! A direct translation to the original optimization problem.
No two-mass assumption is used in this module. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {α x y : ℝ}

def List12RawMin (α h : ℝ) (p : Fin n → ℝ) :=
  Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p

def List12RawPair (strict : Bool) (n : ℕ) [NeZero n] (α x y : ℝ) :=
  if strict then ∀ p q : Fin n → ℝ, List12RawMin α x p → List12RawMin α y q →
    (positiveSupport q).card < (positiveSupport p).card
  else ∃ p q : Fin n → ℝ, List12RawMin α x p ∧ List12RawMin α y q ∧
    (positiveSupport q).card < (positiveSupport p).card

theorem list12_raw_pair (strict : Bool) (ha : 1 < α) :
    Orbit12Pair strict n α x y ↔ List12RawPair strict n α x y := by
  cases strict
  · simp only [Orbit12Pair,List12RawPair,Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨r,s,hr,hs,h⟩
      obtain ⟨p,hp,rfl⟩ := (list12_win_iff ha).mp hr
      obtain ⟨q,hq,rfl⟩ := (list12_win_iff ha).mp hs
      exact ⟨p,q,hp,hq,h⟩
    rintro ⟨p,q,hp,hq,h⟩
    exact ⟨_,_,(list12_win_iff ha).mpr ⟨p,hp,rfl⟩,(list12_win_iff ha).mpr ⟨q,hq,rfl⟩,h⟩
  simp only [Orbit12Pair,List12RawPair,if_true]
  constructor
  · intro h p q hp hq
    exact h _ _ ((list12_win_iff ha).mpr ⟨p,hp,rfl⟩) ((list12_win_iff ha).mpr ⟨q,hq,rfl⟩)
  intro h r s hr hs
  obtain ⟨p,hp,rfl⟩ := (list12_win_iff ha).mp hr
  obtain ⟨q,hq,rfl⟩ := (list12_win_iff ha).mp hs
  exact h p q hp hq

theorem list12_raw_reversal (strict : Bool) (ha : 1 < α) :
    (∃ x ∈ Icc 0 (log n), ∃ y ∈ Icc 0 (log n), x < y ∧ List12RawPair strict n α x y) ↔
      ∃ j : ℕ, j+2 < n ∧
        0 < orbit12Band strict (orbit12Diagram n (j+2)) (orbit11UniformWidth (j+2)) α := by
  simp only [← list12_raw_pair strict ha,orbit12_reversal strict ha]

end Selection
