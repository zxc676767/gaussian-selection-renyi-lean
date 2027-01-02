import Run18PhaseRowCongr
import Run18PhaseChartResult
import Run18RootDirectCount

/-! The extended Gaussian phase has exactly the intended stationary roots on each admissible row. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

theorem phaserow18_core (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ G : ℝ → ℝ, EqOn G (phasechart18F k l m α h) (Ioo 0 1) ∧
      G 0 = 0 ∧ G 1 = 0 ∧ AnalyticOnNhd ℝ G (Ioc 0 1) ∧
      (log ↑(k+l : ℕ) < h → AnalyticOnNhd ℝ G (Icc 0 1)) ∧
      rootdepth18Set G 0 1 = {t : ℝ | Orbit11Root k l m α h t} ∧
      (rootdepth18Set G 0 1).Finite ∧
      (rootdepth18Set G 0 1).ncard = rootdirect18Count k l m α h := by
  obtain ⟨G,he,hl',hr',hf,hf'⟩ := phasechart18_result ha hk hl hm lo hi
  have hs := (phaserow18_set he le_rfl).trans (phasechart18_set ha hk hl hm lo hi)
  refine ⟨G,he,hl',hr',hf,hf',hs,?_⟩
  rw [hs]
  exact ⟨rootfin18_result ha hr h,(rootdirect18_count ha hr hk hl hm lo hi).symm⟩

def phaserow18U (k l m : ℕ) (α h : ℝ) (j : ℕ) :=
  phaserank18At (phasechart18F k l m α h) j

end Selection
