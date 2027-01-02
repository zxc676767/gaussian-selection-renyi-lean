import Run18PhaseRankCut

/-! Clipping the evaluation point below the first zero does not change any integer threshold of the phase. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {x y : ℝ} {N j : ℕ}

variable {F : ℝ → ℝ}

theorem anglerank18_set (hs : ∀ t ∈ rootdepth18Set F 0 1, x < t) (hy : 0 < y) :
    rootdepth18Set F (max x y) 1 = rootdepth18Set F y 1 := by
  apply Subset.antisymm (phaserank18_mono F (le_max_right x y))
  intro t ht
  have ht' := phaserank18_mono F hy.le ht
  exact ⟨⟨max_lt (hs t ht') ht.1.1,ht.1.2⟩,ht.2⟩

theorem anglerank18_clip (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hx : x < 1)
    (hsafe : ∀ t ∈ rootdepth18Set F 0 1, x < t) (hy : y ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    (j:ℝ) < phaserank18C F (max x y) ↔ (j:ℝ) < phaserank18C F y := by
  have hv : max x y ∈ Ioo (0:ℝ) 1 := ⟨hy.1.trans_le (le_max_right _ _),max_lt hx hy.2⟩
  rw [phaserank18_cut hf hr hs hy,phaserank18_cut hf hr hs hv,anglerank18_set hsafe hy.1]

end Selection
