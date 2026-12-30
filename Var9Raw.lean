import Var9Smooth
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

def var9Raw (μ : Measure ℝ) (a f : ℝ → ℝ) (s : ℝ) :=
  ∫ t, f t * var9Weight (a t) s ∂μ

def var9Moment (μ : Measure ℝ) (a f : ℝ → ℝ) (s : ℝ) :=
  var9Raw μ a f s / var9Raw μ a (fun _ => 1) s

variable {μ : Measure ℝ} {a f : ℝ → ℝ}

theorem var9_raw_diff (ha : Continuous a) (hn : ∀ t, 0 ≤ a t)
    (hf : Continuous f) (hi : Integrable f μ)
    (hia : Integrable (fun u => f u*a u) μ) :
    HasDerivAt (var9Raw μ a f) (-(∫ t, f t*a t ∂μ)) 0 := by
  have hc (s : ℝ) : Continuous (fun t => f t * var9Weight (a t) s) := by
    by_cases hs : s < 0
    · simp only [var9Weight,if_pos hs]
      fun_prop
    simp only [var9Weight,if_neg hs]
    fun_prop
  have h : HasDerivAt (var9Raw μ a f) (∫ t, f t * var9Speed (a t) 0 ∂μ) 0 := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t => f t * var9Weight (a t) s)
      (F' := fun s t => f t * var9Speed (a t) s)
      (bound := fun t => |f t * a t|) (x₀ := (0:ℝ)) (μ := μ) (ε := 1) zero_lt_one
      (Eventually.of_forall fun s => (hc s).aestronglyMeasurable) (by simpa [var9Weight] using hi)
      (by simpa [var9Speed] using (hf.mul ha.neg).aestronglyMeasurable (μ := μ)) _ hia.abs _).2
    · filter_upwards with t
      intro s _
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (var9_control (hn t) s) (abs_nonneg _)
    filter_upwards with t
    intro s _
    exact (var9_derivative (a t) s).const_mul (f t)
  simpa only [var9Speed,lt_self_iff_false,if_false,zero_mul,exp_zero,one_mul,mul_neg,neg_zero,
    integral_neg] using h

variable [IsProbabilityMeasure μ]
theorem var9_mass_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ → ℝ) :
    var9Raw μ a (fun _ => 1) 0 = 1 := by simp [var9Raw,var9Weight]

theorem var9_at_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (a f : ℝ → ℝ) :
    var9Moment μ a f 0 = ∫ t, f t ∂μ := by simp [var9Moment,var9_mass_zero,var9Raw,var9Weight]

theorem var9_n_diff (ha : Continuous a) (hn : ∀ t, 0 ≤ a t) (hai : Integrable a μ)
    (hf : Continuous f) (hi : Integrable f μ)
    (hia : Integrable (fun u => f u*a u) μ) :
    HasDerivAt (var9Moment μ a f)
      ((∫ t, f t ∂μ) * (∫ t, a t ∂μ) - ∫ t, f t*a t ∂μ) 0 := by
  have hd := var9_raw_diff ha hn hf hi hia
  have he := var9_raw_diff ha hn (continuous_const (y := 1)) (integrable_const _) (by simpa using hai)
  convert hd.div he (by rw [var9_mass_zero];exact one_ne_zero) using 1
  simp only [var9_mass_zero,var9Raw,var9Weight,lt_self_iff_false,if_false,zero_mul,
    exp_zero,mul_one,one_mul,integral_const]
  simp
  ring

end Selection
