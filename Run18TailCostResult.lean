import Run18TailCostError

/-! Uniform control near the zero face and convergence along every
nonnegative path to zero. No lower bound on the mass is required. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}

variable {ε : ℝ} {g : ι → ℝ}

theorem tailcost18_near (hb : Tendsto b F (𝓝[>] 0)) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in F, ∀ y ∈ Icc (0:ℝ) δ, |tailcost18J (b i) y| < ε := by
  have ht : Tendsto tailcost18H (𝓝 0) (𝓝 0) := by
    simpa only [tailcost18_h_zero] using tailcost18_h_cont.tendsto 0
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (ht (gt_mem_nhds he))
  refine ⟨min (exp (-1)) (d/2),lt_min (exp_pos _) (half_pos hd),?_⟩
  filter_upwards [tailcost18_error hb] with i hi
  intro z hz
  have h : z ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
    exact (hz.2.trans (min_le_right _ _)).trans_lt (half_lt_self hd)
  exact (hi z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩).trans_lt (hs h)

theorem tailcost18_vanish (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 0)) (hp : ∀ᶠ i in F, 0 ≤ g i) :
    Tendsto (fun i => tailcost18U (b i) (g i)) F (𝓝 0) := by
  have hl := ((shiftpair18_continuous.tendsto 0).comp hg).const_mul tailenv18L
  rw [shiftpair18_zero,mul_zero] at hl
  have hh := hl.neg
  rw [neg_zero] at hh
  have he := (tailcost18_endpoint hb).and
    (hp.and (hg.eventually (gt_mem_nhds (exp_pos (-1)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hl ?_ ?_
  · filter_upwards [he] with i hi
    exact (abs_le.mp (hi.1 _ ⟨hi.2.1,le_of_lt hi.2.2⟩)).1
  filter_upwards [he] with i hi
  exact (abs_le.mp (hi.1 _ ⟨hi.2.1,le_of_lt hi.2.2⟩)).2

end Selection
