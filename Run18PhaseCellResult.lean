import Run18PhaseCellExtend
import Run18PhaseCellWeight
import Run18PhaseCellFtc

/-! The weighted phase integral on a cell equals the difference of its one-sided boundary terms. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phasecell18_result (hab : a < b) (hf : ∀ t ∈ Icc a b, AnalyticAt ℝ F t)
    (hn : ∀ t ∈ Ioo a b, F t ≠ 0) (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t) :
    rootmass18On (phasecell18Weight F g) a b
      (g a * phasearc18Start F a - g b * phasearc18End F b) := by
  obtain ⟨T,ht,he,hl,hr⟩ := phasecell18_extend hab hf hn
  rw [← hl,← hr]
  apply phasecell18_ftc (F := fun t => g t * T t) hab (fun t h => (hg t h).mul (ht t h))
  intro t h
  have h' : t ∈ Icc a b := ⟨h.1.le,h.2.le⟩
  exact phasecell18_weight (hf t h') (hn t h) ((hg t h').differentiableAt le_rfl) (he t h)

end Selection
