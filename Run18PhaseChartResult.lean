import Run18PhaseChartInterior
import Run18PhaseChartSides
import Run18PhaseCellGlue

/-! Analytic extension through the right merger on every Gaussian row, and through both mergers above the left entropy threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem phasechart18_result (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ G : ℝ → ℝ, EqOn G (phasechart18F k l m α h) (Ioo 0 1) ∧
      G 0 = 0 ∧ G 1 = 0 ∧ AnalyticOnNhd ℝ G (Ioc 0 1) ∧
      (log ↑(k+l : ℕ) < h → AnalyticOnNhd ℝ G (Icc 0 1)) := by
  obtain ⟨R,hR,hv,he⟩ := phasechart18_end ha hk hl hm lo hi
  obtain ⟨L,hw,hL⟩ := phasechart18_start ha hk hl hm lo hi
  let F := phasechart18F k l m α h
  let G := phasecell18Patch 0 1 L F R
  have er : G =ᶠ[𝓝 1] R := phasecell18_right zero_lt_one he L
  have em : ∀ t ∈ Ioo (0:ℝ) 1, G =ᶠ[𝓝 t] F := fun _ ht => phasecell18_mid ht L F R
  have ht : AnalyticOnNhd ℝ G (Ioc 0 1) := by
    intro t h
    rcases h.2.eq_or_lt with e|e
    · rw [e]
      exact hR.congr er.symm
    exact (phasechart18_interior ha hk hl hm lo hi t ⟨h.1,e⟩).congr (em t ⟨h.1,e⟩).symm
  refine ⟨G,fun t h => (em t h).eq_of_nhds,by simp [G,phasecell18Patch,hw],
    er.eq_of_nhds.trans hv,ht,?_⟩
  intro hh t h
  rcases h.1.eq_or_lt with e|e
  · rw [← e]
    exact (hL hh).1.congr (phasecell18_left zero_lt_one (hL hh).2 R).symm
  exact ht t ⟨e,h.2⟩

end Selection
