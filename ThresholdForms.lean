import MillsConclusion
import TriadMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Pi.Bounds

noncomputable section
open Real Selection ProbabilityTheory
namespace SharpGap

def ga : ℝ := (√(2*π))⁻¹
def wo (x : ℝ) := exp (-(x^2)/2)
def zo (x : ℝ) := 11*x^2/100
def fo (x : ℝ) := wo x / (1+zo x) - 4*gaussianPhi x*(1-gaussianPhi x)
def go (x : ℝ) := 4*ga*(2*gaussianPhi x-1) - x*(122/100+zo x)/(1+zo x)^2
def ho (x : ℝ) := 8*ga^2 - exp (x^2/2)*(122/100-66/100*zo x-(zo x)^2)/(1+zo x)^3
def po (x : ℝ) := x*((zo x)^3 + 144/100*(zo x)^2 - 4104/10000*zo x - 2696/10000)
def so (x : ℝ) := exp (x^2/2)/(1+zo x)^4

theorem pdf_eq (x : ℝ) : gaussianPDFReal 0 1 x = ga * wo x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ga, wo]

theorem phi_d (x : ℝ) : HasDerivAt gaussianPhi (ga*wo x) x := by
  rw [← pdf_eq]
  exact gaussianPhi_deriv _

theorem wo_d (x : ℝ) : HasDerivAt wo (-x*wo x) x := by
  convert (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp using 1
  unfold wo
  ring

theorem zo_d (x : ℝ) : HasDerivAt zo (22*x/100) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul 11).div_const 100 using 1
  ring

theorem quad_den_pos (x : ℝ) : 0 < 1+zo x := by unfold zo; positivity

set_option maxHeartbeats 1200000 in
theorem fo_d (x : ℝ) : HasDerivAt fo (wo x * go x) x := by
  convert ((wo_d x).div ((zo_d x).const_add 1) (quad_den_pos x).ne').sub
    (((phi_d x).const_mul 4).mul ((phi_d x).const_sub 1)) using 1
  unfold go
  field_simp [(quad_den_pos x).ne']
  unfold zo
  ring

set_option maxHeartbeats 1600000 in
theorem go_d (x : ℝ) : HasDerivAt go (wo x * ho x) x := by
  convert ((((phi_d x).const_mul 2).sub_const 1).const_mul (4*ga)).sub
    (((hasDerivAt_id' x).mul ((zo_d x).const_add (122/100))).div
      (((zo_d x).const_add 1).pow 2) (pow_ne_zero _ (quad_den_pos x).ne')) using 1
  have he : wo x * exp (x^2/2) = 1 := by
    rw [wo, ← exp_add,show -(x^2)/2+x^2/2 = 0 by ring, exp_zero]
  unfold ho
  rw [mul_sub, ← mul_div_assoc, ← mul_assoc (wo x) (exp _), he]
  field_simp [(quad_den_pos x).ne']
  unfold zo
  ring

set_option maxHeartbeats 2400000 in
theorem ho_d (x : ℝ) : HasDerivAt ho (so x * po x) x := by
  have he : HasDerivAt (fun t : ℝ => exp (t^2/2)) (x*exp (x^2/2)) x := by
    convert (((hasDerivAt_id' x).pow 2).div_const 2).exp using 1
    ring
  have hn := (((zo_d x).const_mul (66/100)).const_sub (122/100)).sub ((zo_d x).pow 2)
  convert (((he.mul hn).div (((zo_d x).const_add 1).pow 3)
    (pow_ne_zero _ (quad_den_pos x).ne')).const_sub (8*ga^2)) using 1
  unfold so po
  field_simp [(quad_den_pos x).ne']
  unfold zo
  ring

end SharpGap
