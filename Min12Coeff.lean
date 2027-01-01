import Min12Radial

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

def min12Even (A : ℝ) (j : ℕ) := A^j/(2*(j.factorial:ℝ))
def min12Odd (A c : ℝ) (j : ℕ) := c*scoreNormalConst*min12Moment A c j/(j.factorial:ℝ)
def min12Source (A c : ℝ) (j : ℕ) :=
  c*scoreNormalConst*(A-c^2/2)^j/(j.factorial:ℝ)

theorem min12_kernel_deriv (A c u : ℝ) :
    HasDerivAt (min12Kernel A c)
      (2*A*u*min12Kernel A c u+c*scoreNormalConst*exp ((A-c^2/2)*u^2)) u := by
  have hp := (gaussianPhi_deriv (c*u)).comp u ((hasDerivAt_id' u).const_mul c)
  convert ((((hasDerivAt_id' u).pow 2).const_mul A).exp.mul hp) using 1
  rw [min12Kernel,scoreNormal_identity,show (A-c^2/2)*u^2=A*u^2+ -((c*u)^2)/2 by ring,
    exp_add]
  norm_num
  ring

theorem min12_theta_deriv (A c v : ℝ) :
    HasDerivAt (min12Theta A c) (-(c^2)*v) v := by
  convert ((((hasDerivAt_id' v).pow 2).const_mul (c^2)).div_const 2).const_sub A using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem min12_moment_deriv (A c v : ℝ) (j : ℕ) :
    HasDerivAt (fun u => u*min12Theta A c u^(j+1))
      ((2*(j:ℝ)+3)*min12Theta A c v^(j+1)-2*(j+1:ℝ)*A*min12Theta A c v^j) v := by
  convert (hasDerivAt_id' v).mul ((min12_theta_deriv A c v).pow (j+1)) using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,min12Theta]
  ring

theorem min12_moment_next (A c : ℝ) (j : ℕ) :
    (2*(j:ℝ)+3)*min12Moment A c (j+1)-2*(j+1:ℝ)*A*min12Moment A c j =
      (A-c^2/2)^(j+1) := by
  have hc (k : ℕ) (d : ℝ) : Continuous (fun v => d*min12Theta A c v^k) := by
    unfold min12Theta
    fun_prop
  have h₁ := hc (j+1) (2*(j:ℝ)+3)
  have h₂ := hc j (2*(j+1:ℝ)*A)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => min12_moment_deriv A c v j) ((h₁.sub h₂).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    one_mul,zero_mul,sub_zero,show min12Theta A c 1=A-c^2/2 by simp [min12Theta]] at h
  exact h

theorem min12_coeff_zero (A c : ℝ) :
    min12Even A 0 = 1/2 ∧ min12Odd A c 0 = c*scoreNormalConst ∧
    min12Source A c 0 = c*scoreNormalConst := by
  norm_num [min12Even,min12Odd,min12Source,min12Moment]

set_option maxHeartbeats 750000 in
theorem min12_coeff_next (A c : ℝ) (j : ℕ) :
    min12Even A (j+1) = min12Even A j*A/(j+1:ℝ) ∧
    min12Source A c (j+1) = min12Source A c j*(A-c^2/2)/(j+1:ℝ) ∧
    min12Odd A c (j+1) = (2*A*min12Odd A c j+min12Source A c (j+1))/(2*(j:ℝ)+3) := by
  have hj : (0:ℝ) < j.factorial := by positivity
  simp only [min12Even,min12Source,min12Odd,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  refine ⟨?_,?_,?_⟩
  · rw [pow_succ]
    field_simp
    left
    ring
  · rw [pow_succ]
    field_simp
    ring
  have h := min12_moment_next A c j
  rw [←h]
  field_simp
  ring

end Selection
