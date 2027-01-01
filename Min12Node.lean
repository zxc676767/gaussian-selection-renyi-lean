import Min12Error
import Min12CoeffBound

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

def min12ξ (a b : ℝ) := (2*b-a)/√6
def min12d (a b : ℝ) := (a^2-a*b+b^2)/3

def min12I (a b : ℝ) :=
  ∫ u in (0:ℝ)..1, min12Kernel (-(a^2)/4) (min12ξ a b) u

def min12Tab (a b : ℝ) :=
  min12Integral 160 (-(a^2)/4) (min12ξ a b)

def min12Prob (a b : ℝ) := 1/3 + (a*min12Tab a b + b*min12Tab b a)/(2*√π)

variable {a b : ℝ}

theorem min12_d_formula (a b : ℝ) :
    min12d a b = -(-(a^2)/4)+(min12ξ a b)^2/2 := by
  rw [min12d,min12ξ,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤6)]
  ring

theorem min12_d_symm (a b : ℝ) : min12d a b = min12d b a := by
  unfold min12d
  ring

theorem min12_node_coeff (a b : ℝ) (j : ℕ) :
    |min12Even (-(a^2)/4) j|+|min12Odd (-(a^2)/4) (min12ξ a b) j| ≤
      (1/2+|min12ξ a b| * scoreNormalConst)*(min12d a b)^j/(j.factorial:ℝ) :=
  min12_coeff_bound (by linarith only [sq_nonneg a]) (min12_d_formula a b) j

theorem min12_node_error (hd : min12d a b ≤ 16) :
    |min12I a b-min12Tab a b| < 1/10^90 := by
  have h := min12_d_formula a b
  have hc : |min12ξ a b| ≤ 6 := by
    nlinarith only [h,hd,sq_nonneg a,sq_abs (min12ξ a b),abs_nonneg (min12ξ a b)]
  exact min12_integral_160 (by linarith only [sq_nonneg a]) (by linarith only [h,hd]) hc

theorem min12_node_equality (a b : ℝ) :
    tri8Prob a b = 1/3 + (a*min12I a b+b*min12I b a)/(2*√π) := by
  have hf : Continuous (fun u => a*tri8Weight (a*u) (b*u)) := continuous_const.mul (tri8_weight_cont a b)
  have hg : Continuous (fun u => b*tri8Weight (b*u) (a*u)) := continuous_const.mul (tri8_weight_cont b a)
  rw [tri8Prob,intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)]
  simp only [min12_edge_kernel,intervalIntegral.integral_const_mul,min12I,min12ξ]
  ring

theorem min12_node_probability (hd : min12d a b ≤ 16) :
    |tri8Prob a b-min12Prob a b| ≤ (|a|+|b|)*(1/10^90)/(2*√π) := by
  have ht := min12_node_error hd
  rw [min12_d_symm] at hd
  have hu := min12_node_error hd
  rw [min12_node_equality,min12Prob,add_sub_add_left_eq_sub,←sub_div,abs_div,
    abs_of_pos (show 0 < 2*√π by positivity)]
  exact div_le_div_of_nonneg_right (tri8_linear_error a b ht.le hu.le) (by positivity)

end Selection
