import Gauss15Pack
import MillsConclusion
import TriadMomentsBase

noncomputable section
open Real ProbabilityTheory
namespace Selection

def shift15M (a b : ℝ) := gaussianOmega ((2*b-a)/√6)/√6
def shift15R (a b : ℝ) := tri8Weight a b*shift15M a b

theorem shift15_pos (a b : ℝ) : 0 < tri8Weight a b := by
  unfold tri8Weight
  have hp := gaussianPhi_pos ((2*b-a)/√6)
  positivity

theorem shift15_positive (a b : ℝ) : 0 < tri8Prob a b := by
  rw [←tri8_mass_eval]
  exact tri8_mass_pos _ _

theorem shift15_symm (a b : ℝ) : tri8Prob a b = tri8Prob b a := by
  have h := gauss15_p_swap a b
  rwa [gauss15_p_real,gauss15_p_real,Complex.ofReal_inj] at h

theorem shift15_r (a b : ℝ) : gauss15R a b = (shift15R a b:ℂ) := by
  let z := (2*b-a)/√6
  have h : shift15R a b = exp (-(a^2)/4) * gaussianPDFReal 0 1 z /(2*√Real.pi*√6) := by
    have hp := (gaussianPhi_pos z).ne'
    change exp (-(a^2)/4)*(gaussianPhi z/(2*√Real.pi))*
        (gaussianPDFReal 0 1 z/gaussianPhi z/√6) = _
    field_simp
    ring
  rw [h,gauss15R,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_exp,←gauss15_density_real]
  unfold z
  push_cast
  rfl

theorem shift15_r_swap (a b : ℝ) : shift15R a b = shift15R b a := by
  have h := gauss15_r_swap a b
  rwa [shift15_r,shift15_r,Complex.ofReal_inj] at h

theorem shift15_affine (a u : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (a:ℂ)+u*w) (u:ℂ) z := by
  simpa only [mul_one] using (((hasDerivAt_id' z).const_mul (u:ℂ)).const_add (a:ℂ))

theorem shift15_p (a b u v s : ℝ) :
    HasDerivAt (fun z => tri8Prob (a+u*z) (b+v*z))
      (u*tri8Weight (a+u*s) (b+v*s)+v*tri8Weight (b+v*s) (a+u*s)) s := by
  have hd := (gauss15_p_deriv (shift15_affine a u) (shift15_affine b v) (s:ℂ)).real_of_complex
  simpa only [←Complex.ofReal_mul,←Complex.ofReal_add,gauss15_p_real,gauss15_edge_real,
    Complex.ofReal_re] using hd

theorem shift15_e (a b u v s : ℝ) :
    HasDerivAt (fun z => tri8Weight (a+u*z) (b+v*z))
      (-((a+u*s)*u)/2*tri8Weight (a+u*s) (b+v*s)+(2*v-u)*shift15R (a+u*s) (b+v*s)) s := by
  have hd := (gauss15_edge_deriv
    (shift15_affine a u (s:ℂ)) (shift15_affine b v (s:ℂ))).real_of_complex
  have h2 : (2:ℂ) = ↑(2:ℝ) := by norm_num
  simpa only [gauss15Slope,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_neg,
    ←Complex.ofReal_sub,←Complex.ofReal_div,h2,gauss15_edge_real,shift15_r,Complex.ofReal_re] using hd

end Selection