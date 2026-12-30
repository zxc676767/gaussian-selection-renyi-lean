import Clip10Moments
import Clip10Cross

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_translate {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (u : ℝ) :
    LipschitzWith 1 (fun t => f t + u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,add_sub_add_right_eq_sub,← Real.dist_eq]
  exact hf.dist_le_mul _ _

theorem clip10_translate_sq {f : ℝ → ℝ} (hf : Pg9 f)
    (hz : (∫ t, f t ∂gaussianReal 0 1) = 0) (u : ℝ) :
    (∫ t, (f t+u)^2 ∂gaussianReal 0 1) = (∫ t, (f t)^2 ∂gaussianReal 0 1)+u^2 := by
  have hi := clip10_int hf
  have hj := clip10_int (hf.pow 2)
  have he (t : ℝ) : (f t+u)^2 = (f t)^2 + (2*u)*f t + u^2 := by ring
  simp only [he]
  rw [integral_add (hj.add'' (hi.const_mul _)) (integrable_const _),
    integral_add hj (hi.const_mul _),integral_mul_left,hz]
  simp

theorem clip10_translate_cube {f : ℝ → ℝ} (hf : Pg9 f)
    (hz : (∫ t, f t ∂gaussianReal 0 1) = 0) (u : ℝ) :
    (∫ t, (f t+u)^3 ∂gaussianReal 0 1) = (∫ t, (f t)^3 ∂gaussianReal 0 1) +
      (3*u)*(∫ t, (f t)^2 ∂gaussianReal 0 1) + u^3 := by
  have hi := clip10_int hf
  have hj := clip10_int (hf.pow 2)
  have hk := clip10_int (hf.pow 3)
  have he (t : ℝ) : (f t+u)^3 =
      ((f t)^3 + (3*u)*(f t)^2) + ((3*u^2)*f t + u^3) := by ring
  simp only [he]
  rw [integral_add (hk.add'' (hj.const_mul _)) ((hi.const_mul _).add'' (integrable_const _)),
    integral_add hk (hj.const_mul _),integral_add (hi.const_mul _) (integrable_const _),
    integral_mul_left,integral_mul_left,hz]
  simp

end Selection
