import Run18PivotRowsCount

/-! The direct integral and bounded elimination rule applies to every multiplicity triple, with no admissibility hypothesis in the final equivalence. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

theorem pivotrows18_empty (ha : 1 < α) (hs : ¬ Orbit11Strip upper n k l m h) :
    pivotrows18Count upper n k l m α h = 0 := by
  classical
  rw [pivotrows18_count ha,signrows18_count]
  simp [rootfull18Row,hs]

variable [NeZero n]

theorem pivotrows18_angles (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) :
    pivotrows18Count upper n k l m α h = ((rootmoment18Angles α hs).card : ℝ) := by
  rw [pivotrows18_count ha,signrows18_result ha hh hs]

theorem pivotrows18_result (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (upper : Bool) (k l m : ℕ) :
    0 < pivotrows18Count upper n k l m α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  by_cases hs : Orbit11Strip upper n k l m h
  · rw [pivotrows18_count ha,signrows18_iff ha hh hs]
  rw [pivotrows18_empty ha hs]
  constructor
  · intro he
    exact (lt_irrefl _ he).elim
  rintro ⟨p,ho,hp⟩
  obtain ⟨r,s,t,hr,u,hu,hp',_⟩ := rootclass18_cover ha hh ho
  obtain ⟨rfl,rfl,rfl⟩ := hp.unique hp'
  exact (hs hr).elim

end Selection
