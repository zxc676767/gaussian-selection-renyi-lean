import Run18TraceMerge

/-! Below the equal two-label threshold there is a majority atom.
After merging all other entries, their total is at most u. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {ψ : ℝ → ℝ} {p : Fin n → ℝ} {u : ℝ}

theorem trace18_majority (hs : Trace18 ψ) (hp : Law p) (hu : u ∈ Ioo (0:ℝ) (1/2))
    (he : trace18S ψ p ≤ trace18B ψ u) : ∃ i, 1/2 < p i := by
  by_contra! h
  have hl := trace18_sum (b := 1/2) (by norm_num)
    ((trace18_concave hs).concaveOn.subset (Icc_subset_Icc_right (by norm_num))
      (convex_Icc _ _)) hs.zero hp Finset.univ (fun i _ => h i)
  have hh := trace18_increasing hs (Ioo_subset_Icc_self hu)
    (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2)) hu.2
  apply (he.trans_lt hh).not_le
  unfold trace18B trace18S
  rw [hp.2] at hl
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  linarith only [hl]

theorem trace18_head (hs : Trace18 ψ) (hp : Law p) (hu : u ∈ Ioo (0:ℝ) (1/2))
    (he : trace18S ψ p ≤ trace18B ψ u) :
    ∃ i, 1-p i ∈ Icc (0:ℝ) u := by
  obtain ⟨i,hi⟩ := trace18_majority hs hp hu he
  have hb := sub_nonneg.mpr (law_le_one hp i)
  refine ⟨i,hb,le_of_not_gt fun h => ?_⟩
  have hv : 1-p i ∈ Icc (0:ℝ) (1/2) := ⟨hb,by linarith only [hi]⟩
  have hl := (trace18_increasing hs (Ioo_subset_Icc_self hu) hv h)
  have hf := (trace18_concave hs).concaveOn.subset
    (Icc_subset_Icc_right (sub_le_self (1:ℝ) (hp.1 i))) (convex_Icc _ _)
  exact hl.not_le ((trace18_merge hp i (hu.1.trans h) rfl hf hs.zero).trans he)

end Selection
