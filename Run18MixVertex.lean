import Run18MixMajor
import Run18MixChain

noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ}

theorem mix18_point (hp : Law p) (hs : (positiveSupport p).card = 1) :
    ∃ i, p = Pi.single i (1:ℝ) := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
  have hv := sum_positiveSupport hp
  rw [hi,Finset.sum_singleton] at hv
  refine ⟨i,?_⟩
  funext j
  by_cases h : j = i
  · subst j
    simpa using hv
  rw [Pi.single_eq_of_ne h]
  refine le_antisymm (le_of_not_gt fun hj => ?_) (hp.1 j)
  exact h (Finset.mem_singleton.mp (hi ▸ mem_positiveSupport.mpr hj : j ∈ ({i} : Finset (Fin n))))

theorem mix18_atom (i : Fin n) :
    Law (Pi.single i (1:ℝ)) ∧ positiveSupport (Pi.single i (1:ℝ)) = {i} := by
  constructor
  · constructor
    · intro j
      by_cases h : j = i
      · subst j; simp
      simp [Pi.single_eq_of_ne h]
    simp [Pi.single_apply]
  ext j
  by_cases h : j = i
  · subst j; simp [mem_positiveSupport]
  simp [mem_positiveSupport,h,Pi.single_eq_of_ne h]

theorem mix18_vertex [NeZero n] (hp : Law p) (hs : (positiveSupport p).card = 1) :
    gaussianWidth p = 0 ∧ mix18H p = 0 := by
  obtain ⟨i,rfl⟩ := mix18_point hp hs
  obtain ⟨hz,hc,_⟩ := canonical_scores n
  have hl := width_nonneg hz hc hp
  have hu := mix18_major hp 0 (hz i) (by
    intro x j hj
    have hh := mem_positiveSupport.mpr hj
    rw [(mix18_atom i).2,Finset.mem_singleton] at hh
    subst j
    simp)
  rw [hc i] at hu
  simp at hu
  refine ⟨le_antisymm hu hl,?_⟩
  simp [mix18H,Pi.single_apply]

end Selection
