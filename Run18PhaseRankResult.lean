import Run18PhaseRankAt

/-! For each one-based threshold, the output is the unique zero with the prescribed number of larger zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

theorem phaserank18_result (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hj : j < (rootdepth18Set F 0 1).ncard) :
    phaserank18At F (j+1) ∈ rootdepth18Set F 0 1 ∧
      phaserank18Index F (phaserank18At F (j+1)) = j ∧
      ∀ t ∈ rootdepth18Set F 0 1, phaserank18Index F t = j →
        phaserank18At F (j+1) = t := by
  have h := Finset.mem_range.mpr hj
  rw [← phaserank18_image hf hr hs] at h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  have ht := hs.mem_toFinset.mp hx
  refine ⟨by rw [phaserank18_at hf hr hs ht]; exact ht,
    by rw [phaserank18_at hf hr hs ht],?_⟩
  intro t htz hti
  rw [← hti,phaserank18_at hf hr hs htz]

theorem phaserank18_strict (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hj : j < k) (hk : k < (rootdepth18Set F 0 1).ncard) :
    phaserank18At F (k+1) < phaserank18At F (j+1) := by
  obtain ⟨hx,hxi,_⟩ := phaserank18_result hf hr hs (hj.trans hk)
  obtain ⟨_,hyi,_⟩ := phaserank18_result hf hr hs hk
  by_contra! h
  have he := Set.ncard_le_ncard (phaserank18_mono F h)
    (hs.subset (phaserank18_mono F hx.1.1.le))
  apply (not_le.mpr hj)
  rw [← hyi,← hxi]
  exact he

end Selection
