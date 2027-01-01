import Gauss15Integral
import ScoreDerivBound
import Tri8Weight

noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace Selection

def gauss15φ (z : ℂ) := (scoreNormalConst : ℂ)*Complex.exp (-(z^2)/2)

def gauss15Φ (z : ℂ) := (gaussianPhi 0:ℂ) + gauss15Primitive gauss15φ z

theorem gauss15_density (z : ℂ) : HasDerivAt gauss15φ (-z*gauss15φ z) z := by
  have h := ((((hasDerivAt_id' z).pow 2).neg.div_const 2).cexp).const_mul (scoreNormalConst:ℂ)
  convert h using 1
  unfold gauss15φ
  push_cast
  ring

theorem gauss15_cdf (z : ℂ) : HasDerivAt gauss15Φ (gauss15φ z) z := by
  have hc : Continuous gauss15φ := continuous_iff_continuousAt.mpr
    fun w => (gauss15_density w).continuousAt
  exact (gauss15_primitive gauss15_density (continuous_id.neg.mul hc) z).const_add _

theorem gauss15_density_real (x : ℝ) :
    gauss15φ x = (gaussianPDFReal 0 1 x:ℂ) := by
  rw [scoreNormal_identity,gauss15φ]
  push_cast
  rfl

theorem gauss15_cdf_real (x : ℝ) : gauss15Φ x = (gaussianPhi x:ℂ) := by
  have h1 (y : ℝ) : HasDerivAt (fun s : ℝ => gauss15Φ s) (gauss15φ y) y :=
    (gauss15_cdf _).comp_ofReal
  have h2 (y : ℝ) : HasDerivAt (fun s : ℝ => (gaussianPhi s:ℂ)) (gauss15φ y) y := by
    rw [gauss15_density_real]
    exact (gaussianPhi_deriv y).ofReal_comp
  have h : (fun s : ℝ => gauss15Φ s) = (fun s : ℝ => (gaussianPhi s:ℂ)) := by
    apply eq_of_fderiv_eq (𝕜 := ℝ) (fun y => (h1 y).differentiableAt)
      (fun y => (h2 y).differentiableAt) _ 0
    · simp [gauss15Φ,gauss15Primitive]
    intro y
    exact (h1 y).hasFDerivAt.fderiv.trans (h2 y).hasFDerivAt.fderiv.symm
  exact congrFun h x

def gauss15Edge (a b : ℂ) :=
  Complex.exp (-(a^2)/4) * (gauss15Φ ((2*b-a)/(Real.sqrt 6:ℂ))/(2*(Real.sqrt Real.pi:ℂ)))

theorem gauss15_edge_real (a b : ℝ) :
    gauss15Edge a b = (tri8Weight a b:ℂ) := by
  unfold tri8Weight gauss15Edge
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_div,←gauss15_cdf_real]
  push_cast
  rfl

end Selection
