import Run18PeakTieFlat

/-! A disjoint union description of all maximizing laws at small entropy, valid even at ties and at entropy log two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem peaktie18_union (hc : 1 ≤ c) (hu : 0 < u) (hh : h ∈ Ioc 0 (log 2)) :
    let A := peaktie18Flat c u h
    let B := run18Winners (c+1+1) 1 1 c (1+u) h
    {p : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) h p} = A ∪ B ∧
      Disjoint A B ∧ A.Finite ∧ B.Finite := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hf := upper17_finite (n:=c+1+1) ha h
  refine ⟨?_,?_,hf.subset fun _ hp => hp.1,hf.subset fun _ hp => hp.1⟩
  · ext p
    constructor
    · intro hp
      rcases ordmax18_options hc ha hh hp with hq|hs
      · exact Or.inl ⟨hp,hq⟩
      exact Or.inr ⟨hp,Or.inr hs⟩
    exact fun hp => hp.elim (fun h => h.1) (fun h => h.1)
  apply Set.disjoint_left.mpr
  rintro p ⟨_,ht⟩ ⟨_,hs⟩
  rcases hs with ⟨_,he,_⟩|hs
  · exact Nat.one_ne_zero he
  exact ordmax18_not hs ht

end Selection
