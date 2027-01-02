import Run18RootDepthBound

/-! Strict growth of the initial count when the earlier endpoint is a zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {x y : ℝ}

theorem rootrank18_mono (F : ℝ → ℝ) (h : x ≤ y) :
    rootdepth18Set F 0 x ⊆ rootdepth18Set F 0 y :=
  fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans_le h⟩,hz.2⟩

theorem rootrank18_lt (hf : (rootdepth18Set F 0 1).Finite) (hx : x ∈ rootdepth18Set F 0 1)
    (h : x < y) (hy : y ≤ 1) :
    (rootdepth18Set F 0 x).ncard < (rootdepth18Set F 0 y).ncard := by
  refine Set.ncard_lt_ncard ⟨rootrank18_mono F h.le,?_⟩ (hf.subset (rootrank18_mono F hy))
  intro hs
  have he : x ∈ rootdepth18Set F 0 y := ⟨⟨hx.1.1,h⟩,hx.2⟩
  exact lt_irrefl x (hs he).1.2

end Selection
