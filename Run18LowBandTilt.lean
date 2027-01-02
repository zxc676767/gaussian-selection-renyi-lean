import Run18LowBandPair
import NearMoments

/-! An integrable majorant for the tilted density of a winning label. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem PriceSolution.lowband18_density (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j) (t : ℝ) :
    nearDensity p v (-v j) t * p j ≤ cross (v j-v i) t := by
  rw [nearDensity,neg_neg,← hs.mass j hj,div_mul_cancel₀ _ hj.ne',sub_neg_eq_add]
  simpa only [pairKernel_eq,add_sub_cancel_right] using
    lowband18_cross v hj hi hne.symm (t+v j)

def lowband18Tilt (x u c t : ℝ) :=
  exp (u^2/2-u*c) * cross (u-x) (t-u)

theorem lowband18_tilt (x u c t : ℝ) :
    cross (-x) t * exp (u*(t-c)) = lowband18Tilt x u c t := by
  simp only [lowband18Tilt,cross,pdf_eq,wo,show t-u+(u-x) = t+ -x by ring]
  rw [mul_right_comm _ (gaussianPhi _),mul_assoc ga,← exp_add,← mul_assoc,
    mul_left_comm (exp _),← exp_add,show -(t^2)/2+u*(t-c) = u^2/2-u*c + -((t-u)^2)/2 by ring]

theorem lowband18_tilt_mass (x u c : ℝ) :
    Integrable (lowband18Tilt x u c) ∧
      (∫ t, lowband18Tilt x u c t) = exp (u^2/2-u*c) * gaussianPhi ((u-x)/√2) := by
  refine ⟨((cross_integrable (u-x)).comp_add_right (-u)).const_mul _,?_⟩
  unfold lowband18Tilt
  rw [integral_mul_left,integral_sub_right_eq_self,← pairWin_eq]
  rfl

end Selection
