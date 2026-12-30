import Var9Core

/-! A normalized first variation with a simultaneous linear perturbation. -/
noncomputable section
open Real MeasureTheory
namespace Selection

def act9Moment (μ : Measure ℝ) (a H : ℝ → ℝ) (K : ℝ) (g : ℝ → ℝ) (s : ℝ) :=
  (var9Raw μ a g s + s*K*var9Raw μ a (fun t => g t*H t) s) /
    (var9Raw μ a (fun _ => 1) s + s*K*var9Raw μ a H s)

theorem act9_raw_zero (μ : Measure ℝ) (a g : ℝ → ℝ) :
    var9Raw μ a g 0 = ∫ t, g t ∂μ := by
  simp [var9Raw,var9Weight]

theorem act9_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (a H : ℝ → ℝ)
    (K : ℝ) (g : ℝ → ℝ) : act9Moment μ a H K g 0 = ∫ t, g t ∂μ := by
  rw [act9Moment,var9_mass_zero]
  simp only [zero_mul,add_zero,div_one,act9_raw_zero]

theorem act9_diff {μ : Measure ℝ} [IsProbabilityMeasure μ] {a H g : ℝ → ℝ}
    (ha : Continuous a) (hn : ∀ t, 0 ≤ a t) (hh : Continuous H) (hg : Continuous g)
    (ia : Integrable a μ) (ih : Integrable H μ) (ig : Integrable g μ)
    (iha : Integrable (fun t => H t*a t) μ) (iga : Integrable (fun t => g t*a t) μ)
    (igh : Integrable (fun t => g t*H t) μ)
    (igha : Integrable (fun t => g t*H t*a t) μ) (K : ℝ) :
    HasDerivAt (act9Moment μ a H K g)
      ((∫ t, g t ∂μ) * (∫ t, a t-K*H t ∂μ) - ∫ t, g t*(a t-K*H t) ∂μ) 0 := by
  have dg := var9_raw_diff ha hn hg ig iga
  have dgh := var9_raw_diff ha hn (hg.mul hh) igh igha
  have d1 := var9_raw_diff ha hn (continuous_const (y := 1))
    (integrable_const _) (by simpa using ia)
  have dh := var9_raw_diff ha hn hh ih iha
  have dk := (hasDerivAt_id' (0:ℝ)).mul_const K
  have dN := dg.add (dk.mul dgh)
  have dD := d1.add (dk.mul dh)
  have he : (∫ t, g t*(a t-K*H t) ∂μ) =
      (∫ t, g t*a t ∂μ) - K*(∫ t, g t*H t ∂μ) := by
    rw [show (fun t => g t*(a t-K*H t)) = (fun t => g t*a t-K*(g t*H t)) by
      funext t;ring]
    rw [integral_sub iga (igh.const_mul K),integral_mul_left K]
  rw [he,integral_sub ia (ih.const_mul K),integral_mul_left K]
  convert dN.div dD (by simp [var9_mass_zero]) using 1
  rw [var9_mass_zero]
  simp only [act9_raw_zero,one_mul,zero_mul,add_zero,div_one,one_pow,mul_one]
  ring

end Selection
