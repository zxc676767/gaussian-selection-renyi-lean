import Tri8Ray
import Tri8Taylor

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- Radial kernel before multiplying by the edge normalizing constant.
The odd half of its power series is a one-dimensional moment sequence. -/
def min12Theta (A c v : ℝ) := A-c^2*v^2/2
def min12Kernel (A c u : ℝ) := exp (A*u^2)*gaussianPhi (c*u)

def min12Moment (A c : ℝ) (j : ℕ) := ∫ v in (0:ℝ)..1, min12Theta A c v ^ j

theorem min12_phi_ray (z : ℝ) :
    gaussianPhi z = 1/2 + z*scoreNormalConst*
      (∫ v in (0:ℝ)..1, exp (-(z^2*v^2)/2)) := by
  have hd (v : ℝ) : HasDerivAt (fun t => gaussianPhi (z*t))
      (z*scoreNormalConst*exp (-(z^2*v^2)/2)) v := by
    convert (gaussianPhi_deriv (z*v)).comp v ((hasDerivAt_id' v).const_mul z) using 1
    rw [scoreNormal_identity,mul_pow]
    ring
  have hc : Continuous (fun v => z*scoreNormalConst*exp (-(z^2*v^2)/2)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hd v) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul,mul_one,mul_zero,SharpGap.phi_zero] at he
  rw [he]
  ring

theorem min12_kernel_eq (A c u : ℝ) :
    min12Kernel A c u = (1/2)*exp (A*u^2)+c*scoreNormalConst*u*
      (∫ v in (0:ℝ)..1, exp (min12Theta A c v*u^2)) := by
  have he : exp (A*u^2)*(∫ v in (0:ℝ)..1, exp (-((c*u)^2*v^2)/2)) =
      ∫ v in (0:ℝ)..1, exp (min12Theta A c v*u^2) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [←exp_add,min12Theta]
    congr 1
    ring
  rw [min12Kernel,min12_phi_ray,←he]
  ring

theorem min12_edge_kernel (a b u : ℝ) :
    tri8Weight (a*u) (b*u) =
      1/(2*√π)*min12Kernel (-(a^2)/4) ((2*b-a)/√6) u := by
  rw [tri8Weight,min12Kernel,show (2*(b*u)-a*u)/√6=(2*b-a)/√6*u by ring,
    show -((a*u)^2)/4 = -(a^2)/4*u^2 by ring]
  ring

theorem min12_theta_bounds {A c v : ℝ} (ha : A ≤ 0)
    (hd : -16 ≤ A-c^2/2) (hv : v ∈ Icc (0:ℝ) 1) :
    |min12Theta A c v| ≤ 16 := by
  unfold min12Theta
  rw [abs_le]
  constructor
  · linarith only [hd,mul_le_of_le_one_right (sq_nonneg c) (show v^2 ≤ 1 from pow_le_one₀ hv.1 hv.2)]
  linarith only [ha,mul_nonneg (sq_nonneg c) (sq_nonneg v)]

end Selection
