import Run18DilationPoint
import Run18DilationTerm

/-! Reduction of the integrated inequality to the weighted binary term. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {x y d a b : ℝ}

theorem dilation18_integrate (hm : 0 < m) (hl : m < l)
    (hi : Integrable (dilation18Area m x)) (hj : Integrable (dilation18Area l y))
    (ht : (l:ℝ)*(∫ t, dilation18Term m l x y t) ≤ m*(∫ t, dilation18Term m l x x t)) :
    (∫ t, dilation18Area l y t) ≤ ∫ t, dilation18Area m x t := by
  have hx := (dilation18_term hm hl.le hm x hi).const_mul (m:ℝ)
  have hy := (dilation18_term hm hl.le (hm.trans hl) x hj).const_mul (l:ℝ)
  have hu := integral_mono (hj.add hx) (hi.add hy) (dilation18_point hm hl x y)
  simp only [Pi.add_apply] at hu
  rw [integral_add hj hx,integral_add hi hy,integral_mul_left,integral_mul_left] at hu
  linarith only [hu,ht]

end Selection
