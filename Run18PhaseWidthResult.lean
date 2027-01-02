import Run18PhaseWidthInterior
import Run18PhaseWidthSides

/-! An analytic Gaussian width on the right-closed interval with explicit vertex values at all finite mergers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem phasewidth18_result (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ W : ℝ → ℝ, EqOn W (orbit11Track k l m α h) (Ioo 0 1) ∧
      W 1 = orbit11Track k 0 (l+m) α h (1/2) ∧ AnalyticOnNhd ℝ W (Ioc 0 1) ∧
      (log ↑(k+l : ℕ) < h → W 0 = orbit11Track (k+l) 0 m α h (1/2) ∧ AnalyticOnNhd ℝ W (Icc 0 1)) := by
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B : Orbit11Block (k+l+m) k l m := Orbit11Block.canon (le_refl (k+l+m))
  obtain ⟨R,hR,hv,he⟩ := phasewidth18_end B ha hk hl hm lo hi
  obtain ⟨L,hL⟩ := phasewidth18_start B ha hk hl hm lo hi
  let F := orbit11Track k l m α h
  let W := phasecell18Patch 0 1 L F R
  have er : W =ᶠ[𝓝 1] R := phasecell18_right zero_lt_one he L
  have em : ∀ t ∈ Ioo (0:ℝ) 1, W =ᶠ[𝓝 t] F := fun _ ht => phasecell18_mid ht L F R
  have ht : AnalyticOnNhd ℝ W (Ioc 0 1) := by
    intro t h
    rcases h.2.eq_or_lt with e|e
    · rw [e]
      exact hR.congr er.symm
    exact (phasewidth18_interior ha hk hl hm lo hi t ⟨h.1,e⟩).congr (em t ⟨h.1,e⟩).symm
  refine ⟨W,fun t h => (em t h).eq_of_nhds,er.eq_of_nhds.trans hv,ht,?_⟩
  intro hh
  obtain ⟨hd,hw,hl'⟩ := hL hh
  have el : W =ᶠ[𝓝 0] L := phasecell18_left zero_lt_one hl' R
  refine ⟨el.eq_of_nhds.trans hw,?_⟩
  intro t h
  rcases h.1.eq_or_lt with e|e
  · rw [← e]
    exact hd.congr el.symm
  exact ht t ⟨e,h.2⟩

end Selection
