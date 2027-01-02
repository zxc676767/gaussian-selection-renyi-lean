import Run18RootArcAnalytic

/-! Every labelled coordinate of the three-group ray is analytic, including coordinates outside the support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem Orbit11Block.rootpath18_ray (B : Orbit11Block n k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (i : Fin n) (z : Upper17Plane) :
    AnalyticAt ℝ (fun y : Upper17Plane => B.ray y.1 y.2 i) z := by
  have hA : AnalyticAt ℝ (fun y : Upper17Plane => orbit11A k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11A,orbit11J] using
      upper17_analyticA hk l m 0 z
  have hB : AnalyticAt ℝ (fun y : Upper17Plane => orbit11B k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11B,orbit11J] using
      upper17_analyticB hl k m 0 z
  have hC : AnalyticAt ℝ (fun y : Upper17Plane => orbit11C k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11C,orbit11J] using
      upper17_analyticC hm k l 0 z
  by_cases ha : i ∈ B.first
  · simp only [ray,B.vecA ha]; exact hA
  by_cases hb : i ∈ B.second
  · simp only [ray,B.vecB hb]; exact hB
  by_cases hc : i ∈ B.third
  · simp only [ray,B.vecC hc]; exact hC
  simp only [ray,vector,if_neg ha,if_neg hb,if_neg hc]
  exact analyticAt_const

end Selection
