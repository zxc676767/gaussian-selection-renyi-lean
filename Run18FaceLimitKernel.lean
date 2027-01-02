import Run18ThresholdBase

/-! Pointwise Gaussian kernels at a disappearing tail. A single fixed
leading label already supplies an integrable majorant at each test point. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem facelimit18_dom {j : ℕ} (hj : 0 < j) (m : ℕ) (d x w t : ℝ) :
    ‖winning18K j m d x t * gaussianOmega (t-w)‖ ≤
      gaussianK (nearUniform j) 0 t * gaussianOmega (t-w) := by
  have hu := (gaussianOmega_pos (t-w)).le
  have h0 := pow_nonneg (gaussianPhi_pos t).le j
  have h1 := (gaussianPhi_pos (t+d)).le
  have h2 := pow_nonneg (gaussianPhi_pos (t+x)).le m
  unfold winning18K
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) hu),rank_K hj]
  apply mul_le_mul_of_nonneg_right _ hu
  exact (mul_le_of_le_one_right (mul_nonneg h0 h1)
    (pow_le_one₀ (gaussianPhi_pos _).le (gaussianPhi_le_one _))).trans
      (mul_le_of_le_one_right h0 (gaussianPhi_le_one _))

theorem facelimit18_cont (j m : ℕ) (d x w : ℝ) :
    Continuous (fun t => winning18K j m d x t * gaussianOmega (t-w)) := by
  have hc := threshold18_phi
  have ho : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  unfold winning18K
  fun_prop

theorem facelimit18_kernel {ι : Type*} {l : Filter ι} {d x : ι → ℝ}
    (j m : ℕ) (hd : Tendsto d l (𝓝 0)) (hx : Tendsto x l atTop) (t : ℝ) :
    Tendsto (fun i => winning18K j m (d i) (x i) t) l
      (𝓝 (gaussianK (nearUniform (j+1)) 0 t)) := by
  have ht : Tendsto (fun i => t+x i) l atTop := by
    refine tendsto_atTop.mpr (fun r => ?_)
    filter_upwards [hx.eventually (eventually_ge_atTop (r-t))] with i hi
    linarith only [hi]
  have h := (((threshold18_phi.tendsto _).comp (hd.const_add t)).const_mul
    (gaussianPhi t ^ j)).mul ((triad_Phi_top.comp ht).pow m)
  rw [add_zero,one_pow,mul_one,← pow_succ] at h
  rw [rank_K (Nat.succ_pos j)]
  exact h

end Selection
