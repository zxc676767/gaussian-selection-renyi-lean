import Slide10Bound

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def slide10Raw (μ : Measure ℝ) (x k K : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  ∫ t, f t * slide10Weight x k K s t ∂μ

def slide10Moment (μ : Measure ℝ) (x k K : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  slide10Raw μ x k K f s / slide10Raw μ x k K (fun _ => 1) s

theorem slide10_raw_diff {μ : Measure ℝ} (hi : Act9Finite μ) (x : ℝ)
    {k K : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : Pg9 g) :
    HasDerivAt (slide10Raw μ x k K g)
      (-(∫ t, g t*(k*slide10W x t-K*slide10H x t) ∂μ)) 0 := by
  have hc (s : ℝ) : Continuous (fun t => g t*slide10Weight x k K s t) := by
    have hv : Continuous (var9Weight 1) :=
      continuous_iff_continuousAt.mpr fun u => (var9_derivative 1 u).continuousAt
    have hu : Continuous (slide10U x k s) :=
      continuous_const.mul ((slide10_h (x+s)).1.sub (slide10_h x).1)
    exact hg.1.mul ((hv.comp hu).mul (continuous_const.add (continuous_const.mul (slide10_h (x+s)).1)))
  have hd : HasDerivAt (slide10Raw μ x k K g) (∫ t, g t * slide10Speed x k K 0 t ∂μ) 0 := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t => g t * slide10Weight x k K s t)
      (F' := fun s t => g t * slide10Speed x k K s t)
      (bound := fun t => |g t| * slide10Bound x k K t) (x₀ := (0:ℝ)) (μ := μ) (ε := 1) zero_lt_one
      (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
      (by simpa [slide10_zero] using hi hg) _ _
      (hi (hg.abs.mul (slide10_bound_pg x k K))) _).2
    · simp only [slide10_speed]
      exact (hg.1.mul (((continuous_const.mul (pg9_shift x).1).sub
        (continuous_const.mul (slide10_h x).1)).neg)).aestronglyMeasurable
    · filter_upwards with t
      intro s hs
      rw [Real.norm_eq_abs,abs_mul]
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs
      exact mul_le_mul_of_nonneg_left (slide10_control x hk hK hs.le t) (abs_nonneg _)
    filter_upwards with t
    intro s _
    exact (slide10_deriv x k K s t).const_mul (g t)
  simpa only [slide10_speed,mul_neg,integral_neg] using hd

end Selection
