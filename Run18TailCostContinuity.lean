import Run18TailCostBase

/-! Continuity of the scaled objective on any closed nonnegative
interval which stays strictly below the upper probability endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}

theorem tailcost18_cont (hu : 0 < u) (hx : centerlaw18R u * x < 1) :
    ContinuousOn (tailcost18U u) (Icc 0 x) := by
  have h : MapsTo (fun y => centerlaw18R u*y) (Icc 0 x) (Ico 0 1) := by
    intro y hy
    have hr := (centerlaw18_radius u).le
    exact ⟨mul_nonneg hr hy.1,(mul_le_mul_of_nonneg_left hy.2 hr).trans_lt hx⟩
  have hw := quant18_w_cont.comp (continuous_const.mul continuous_id').continuousOn h
  exact continuousOn_const.mul ((hw.div_const _).sub
    (continuousOn_const.mul ((tailcost18_charge_cont hu).continuousOn.div_const _)))

theorem tailcost18_j_cont (hu : 0 < u) (hx : centerlaw18R u * x < 1) :
    ContinuousOn (tailcost18J u) (Icc 0 x) :=
  (tailcost18_cont hu hx).sub (continuousOn_const.mul shiftpair18_continuous.continuousOn)

theorem tailcost18_lt (hb : Tendsto b F (𝓝[>] 0)) (x : ℝ) :
    ∀ᶠ i in F, centerlaw18R (b i)*x < 1 := by
  have h := (centerlaw18_zero hb).mul_const x
  rw [zero_mul] at h
  exact h.eventually (gt_mem_nhds zero_lt_one)

end Selection
