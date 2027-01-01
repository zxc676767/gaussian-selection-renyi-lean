import Tri8Closed

/-! A unit-interval exponential formula for every edge weight. -/
noncomputable section
open Real
namespace Selection

theorem tri8_unit_phi_deriv (z t : ℝ) :
    HasDerivAt (fun u => gaussianPhi ((z*u)/√6)/(2*√π))
      (z/(4*π*√3)*exp (-(z^2*t^2)/12)) t := by
  have hd := (tri8_phi_gaussian (z/2*t)).comp t ((hasDerivAt_id' t).const_mul (z/2))
  simp only [Function.comp_def,show ∀ u : ℝ, 2*(z/2*u) = z*u by intro u; ring] at hd
  convert hd using 1
  rw [show -((z/2*t)^2)/3 = -(z^2*t^2)/12 by ring]
  ring

theorem tri8_unit_phi (z : ℝ) :
    gaussianPhi (z/√6)/(2*√π) =
      1/(4*√π)+z/(4*π*√3)*(∫ t in (0:ℝ)..1, exp (-(z^2*t^2)/12)) := by
  have hc : Continuous (fun t : ℝ => z/(4*π*√3)*exp (-(z^2*t^2)/12)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => tri8_unit_phi_deriv z t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul,mul_one,mul_zero,zero_div,SharpGap.phi_zero] at he
  rw [he]
  ring

def tri8UnitWeight (a b : ℝ) := exp (-(a^2)/4)*
  (1/(4*√π)+(2*b-a)/(4*π*√3)*(∫ t in (0:ℝ)..1, exp (-((2*b-a)^2*t^2)/12)))

theorem tri8_weight_unit (a b : ℝ) : tri8Weight a b = tri8UnitWeight a b := by
  unfold tri8Weight tri8UnitWeight
  rw [tri8_unit_phi]

end Selection
