import Run18RootRowsLift
import Run18RootArcResult

/-! Infinitely many stationary angles force stationarity everywhere on the open interval and a positive scale at each endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootconst18_series (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hi : rootrows18Many k l m α h) :
    (∀ t ∈ Ioo (0:ℝ) 1, Orbit11Root k l m α h t) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∃ d, Orbit11Scale k l m α h t d := by
  have he := rootarc18_result ha hl hi
  constructor
  · intro t ht
    obtain ⟨d,hd⟩ := (he t (Ioo_subset_Icc_self ht)).self_of_nhds
    exact rootrows18_lift ha hk hl hm ht hd
  intro t ht
  obtain ⟨d,hd⟩ := (he t ht).self_of_nhds
  exact ⟨d,hd.1,hd.2.1⟩

end Selection
