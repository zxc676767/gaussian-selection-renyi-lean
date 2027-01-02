import Run18RootArcAnalytic

/-! The stationarity equation transforms algebraically under the two adjacent transpositions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootflip18_zero {a b c : ℝ} (hu : u < 0)
    (he : a-b-u*(a-c) = 0) : b-a-(-u/(1-u))*(b-c) = 0 := by
  have hn : 1-u ≠ 0 := by linarith
  rw [div_mul_eq_mul_div,sub_eq_zero,eq_div_iff hn]
  linarith only [he]

theorem rootflip18_one {a b c : ℝ} (hu : 1 < u)
    (he : a-b-u*(a-c) = 0) : a-c-(1/u)*(a-b) = 0 := by
  rw [div_mul_eq_mul_div,sub_eq_zero,eq_div_iff (zero_lt_one.trans hu).ne']
  linarith only [he]

end Selection
