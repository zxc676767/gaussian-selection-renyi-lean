import Run18RootRankAt

/-! A single finite image of prefix integrals gives the complete zero set. Neither a recursive search nor a prior cardinality bound is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {x y : ℝ}

def rootrank18List (F : ℝ → ℝ) : Finset ℝ :=
  (Finset.range (rootintegral18Count F 0 1)).image (rootrank18At F)

theorem rootrank18_result (hc : ContinuousOn F (Ioo 0 1))
    (hf : (rootdepth18Set F 0 1).Finite) :
    rootrank18List F = hf.toFinset := by
  have hn : rootintegral18Count F 0 1 = (rootdepth18Set F 0 1).ncard :=
    (rootintegral18_result hc le_rfl le_rfl zero_lt_one hf).2.2
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have hx' := hf.mem_toFinset.mp hx
    exact Finset.mem_image.mpr ⟨(rootdepth18Set F 0 x).ncard,
      Finset.mem_range.mpr (by rw [hn]; exact rootrank18_lt hf hx' hx'.1.2 le_rfl),
      rootrank18_at hc hf hx'⟩
  unfold rootrank18List
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_range,hn,Set.ncard_eq_toFinset_card _ hf]

theorem rootrank18_mem (hc : ContinuousOn F (Ioo 0 1))
    (hf : (rootdepth18Set F 0 1).Finite) :
    x ∈ rootrank18List F ↔ x ∈ Ioo (0:ℝ) 1 ∧ F x = 0 := by
  rw [rootrank18_result hc hf,hf.mem_toFinset]
  rfl

end Selection
