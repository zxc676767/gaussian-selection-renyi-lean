import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bernstein lower bounds on the closed interval and the numerical
parts of the error estimates used in the scalar comparison. -/
noncomputable section
open Real
namespace Selection

def zoneBern (M : ℕ) (d : ℕ → ℝ) (w : ℝ) :=
  ∑ j ∈ Finset.range (M+1), w^j * (1-w)^(M-j) * (M.choose j : ℝ) * d j

theorem zone_bern {M : ℕ} {d : ℕ → ℝ} {w ε : ℝ}
    (hw : 0 ≤ w) (hu : w ≤ 1) (hd : ∀ j ≤ M, ε ≤ d j) :
    ε ≤ zoneBern M d w := by
  have hn := sub_nonneg.mpr hu
  calc
    ε = (w + (1-w))^M * ε := by rw [show w+(1-w) = 1 by ring,one_pow,one_mul]
    _ = ∑ j ∈ Finset.range (M+1), w^j * (1-w)^(M-j) * (M.choose j : ℝ) * ε := by
      rw [add_pow,Finset.sum_mul]
    _ ≤ zoneBern M d w := by
      unfold zoneBern
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (hd j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) ?_
      exact mul_nonneg (mul_nonneg (pow_nonneg hw _) (pow_nonneg hn _)) (Nat.cast_nonneg _)

/-- The degree-127 truncation allowance for all panels, including
two separate tail allowances. -/
theorem zone_gauss_scale :
    60*(2*10^6*(7/2:ℝ)^(-127:ℤ)/(7/2-1)) + 2/10^54 < 1/10^50 := by
  norm_num

/-- Propagation of a moment error of at most ten to the power -50
through the polynomial and exponential at one real node. -/
theorem zone_node_scale :
    3*10^4*101^2*exp 30*(1/10^50) < 1/10^27 := by
  have h := pow_le_pow_left₀ (exp_pos 1).le
    (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 30
  rw [← exp_nat_mul] at h
  have he : exp 30 ≤ (3:ℝ)^30 := by simpa using h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 3*10^4*101^2)) (by norm_num : (0:ℝ) ≤ 1/10^50)) (by norm_num)

theorem zone_interpolation_scale :
    768*(1/10^27+2*10^40*(3/2:ℝ)^(-383:ℤ)/(3/2-1)) +
      2*10^40*(3/2:ℝ)^(-383:ℤ)/(3/2-1) < 1/10^22 := by
  norm_num

theorem zone_err {P Q B : ℝ}
    (h1 : |P-Q| ≤ 768*(1/10^27 + 2*10^40*(3/2:ℝ)^(-383:ℤ)/(3/2-1)))
    (h2 : |Q-B| ≤ 2*10^40*(3/2:ℝ)^(-383:ℤ)/(3/2-1))
    (hp : 1/10^18 ≤ P) : 0 < B := by
  have h : |P-B| < 1/10^22 :=
    ((abs_sub_le P Q B).trans (add_le_add h1 h2)).trans_lt zone_interpolation_scale
  linarith only [(abs_lt.mp h).2,hp,show (1:ℝ)/10^22 < 1/10^18 by norm_num]

end Selection
