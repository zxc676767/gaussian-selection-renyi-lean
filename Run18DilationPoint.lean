import Run18DilationLine
import Run18DilationWindow
import TriadMoments

/-! Change in the integrand bounded by a difference of weighted
binary tails at the same unshifted argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {x y d a b : ℝ}

theorem dilation18_point (hm : 0 < m) (hl : m < l) (x y t : ℝ) :
    dilation18Area l y t + m*dilation18Term m l x x t ≤
      dilation18Area m x t + l*dilation18Term m l x y t := by
  have ht := dilation18_line hm hl
    (a := gaussianPhi (t+x)) ⟨gaussianPhi_pos _,gaussianPhi_le_one _⟩ (gaussianPhi_pos (t+y)).le
  rw [show 1-gaussianPhi (t+y) = gaussianPhi (-(t+y)) by linarith only [triad_phi_add_neg (t+y)],
    show 1-gaussianPhi (t+x) = gaussianPhi (-(t+x)) by linarith only [triad_phi_add_neg (t+x)]] at ht
  unfold dilation18Area dilation18Term dilation18Weight
  linarith only [mul_le_mul_of_nonneg_left ht (gaussianPhi_pos t).le]

end Selection
