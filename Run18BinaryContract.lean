import Run18BinaryQuantile

noncomputable section
open Real Set Finset
namespace Selection

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {u v : ℝ}

theorem bin18_contract (a : ι → ℝ) (huv : u < v) :
    bin18Q a v - bin18Q a u < v-u := by
  have hh := sub_pos.mpr (bin18_increase a huv)
  have h := bin18_cross (a := fun i => bin18Q a u + a i) (bin18_eval a u).symm hh
  have hr : (∏ i, gaussianPhi (bin18Q a u+a i + (bin18Q a v-bin18Q a u))) =
      bin18CDF a (bin18Q a v) := by
    refine prod_congr rfl fun i _ => ?_
    congr 1
    ring
  rw [hr,bin18_eval] at h
  linarith only [gaussianPhi_strict.lt_iff_lt.mp h]

theorem bin18_decreasing (a : ι → ℝ) : StrictAnti (fun x => bin18Q a x-x) := by
  intro u v huv
  dsimp only
  linarith only [bin18_contract a huv]

theorem bin18_strict_dist (a : ι → ℝ) {u v : ℝ} (h : u ≠ v) :
    dist (bin18Q a u) (bin18Q a v) < dist u v := by
  rw [Real.dist_eq,Real.dist_eq]
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_of_neg (sub_neg.mpr (bin18_increase a h)),abs_of_neg (sub_neg.mpr h),
      neg_sub,neg_sub]
    exact bin18_contract a h
  rw [abs_of_pos (sub_pos.mpr (bin18_increase a h)),abs_of_pos (sub_pos.mpr h)]
  exact bin18_contract a h

theorem bin18_lipschitz (a : ι → ℝ) : LipschitzWith 1 (bin18Q a) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [NNReal.coe_one,one_mul]
  by_cases h : u = v
  · simp [h]
  exact (bin18_strict_dist a h).le

end Selection
