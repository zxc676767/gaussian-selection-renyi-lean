import ReverseRoot
import OmegaRatio

noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

def centerKernel (p v : Fin n → ℝ) (x y t : ℝ) :=
  gaussianK p v t * gaussianOmega (t+y) * (gaussianReverseSum p v t - gaussianM p v x)

theorem centerKernel_integral (hp : Law p) (v : Fin n → ℝ) (x y : ℝ) :
    Integrable (centerKernel p v x y) ∧
    (∫ t, centerKernel p v x y t) = (gaussianM p v y - gaussianM p v x)*gaussianJ p v (-y) := by
  have hi : Integrable (fun t => gaussianK p v t * gaussianOmega (t - -y) *
      gaussianReverseSum p v t) := by
    apply ((gaussianJ_integral_deriv hp v (-y)).1.comp_add_right y).congr
    filter_upwards with t
    simp only [scoreDerivative_sum, sub_neg_eq_add, add_neg_cancel_right]
  have hm := (gaussianJ_kernel_integrable hp v (-y)).mul_const (gaussianM p v x)
  have he : centerKernel p v x y = fun t =>
      gaussianK p v t * gaussianOmega (t - -y) * gaussianReverseSum p v t -
      gaussianK p v t * gaussianOmega (t - -y) * gaussianM p v x := by
    ext t
    rw [centerKernel, sub_neg_eq_add, mul_sub]
  rw [he]
  refine ⟨hi.sub hm, ?_⟩
  rw [integral_sub hi hm, integral_mul_right, ← gaussianJ_deriv_sum hp v (-y), sub_mul]
  change deriv (gaussianJ p v) (-y) - gaussianJ p v (-y) * gaussianM p v x = _
  rw [mul_comm (gaussianJ p v (-y))]
  unfold gaussianM
  rw [div_mul_cancel₀ _ (gaussianJ_pos hp v _).ne']

theorem centerKernel_shift (p v : Fin n → ℝ) (x y t : ℝ) :
    centerKernel p v x y t = centerKernel p v x x t * omegaRatio x t y := by
  unfold centerKernel omegaRatio
  field_simp [(gaussianOmega_pos (t+x)).ne']
  ring

end Selection
