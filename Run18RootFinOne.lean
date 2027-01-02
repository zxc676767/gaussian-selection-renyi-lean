import Run18RootHighResult
import Run18RootFinPair

/-! The merger and high-entropy arguments cover every entropy for a leading singleton. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootfin18_one (ha : 1 < α) (hl : 0 < l) (hm : 0 < m) (h : ℝ) :
    {u : ℝ | Orbit11Root 1 l m α h u}.Finite := by
  rcases le_or_gt h (log ↑(l+m : ℕ)) with hh|hh
  · apply rootrows18_result ha Nat.one_pos hl hm
    rwa [show 1+l+m - min 1 (min l m) = l+m by omega]
  exact roothigh18_result ha hl hm hh

theorem rootfin18_singleton (ha : 1 < α) (hs : k = 1 ∨ l = 1 ∨ m = 1) (h : ℝ) :
    {u : ℝ | Orbit11Root k l m α h u}.Finite := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · exact rootfin18_pair k m α h
  by_contra hi
  change rootrows18Many k l m α h at hi
  obtain ⟨u,hu⟩ := hi.nonempty
  change Orbit11Root k l m α h u at hu
  have hk := hu.shape.left
  have hm := hu.shape.right
  obtain ⟨he,_,_,hf,_⟩ := rootrows18_many ha hk hl hm hi
  rcases hs with rfl|rfl|rfl
  · exact hi (rootfin18_one ha hl hm h)
  · exact he (rootfin18_one ha hk hm h)
  exact hf (rootfin18_one ha hk hl h)

end Selection
