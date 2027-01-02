import Run18SignTaylorPoly

/-! Taylor coefficients and ordinary derivatives differ by a positive factorial, including order zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

def signindicator18D (p : ℝ[X]) (j : ℕ) (z : ℝ) :=
  ((derivative^[j]) p).eval z

theorem signindicator18_deriv (p : ℝ[X]) (j : ℕ) (z : ℝ) :
    signindicator18D p j z = (j.factorial : ℝ) * (taylor z p).coeff j := by
  unfold signindicator18D
  rw [← factorial_smul_hasseDeriv,LinearMap.smul_apply,nsmul_eq_mul,
    eval_natCast_mul,taylor_coeff]

theorem signindicator18_nonneg (p : ℝ[X]) (j : ℕ) (z : ℝ) :
    0 ≤ signindicator18D p j z ↔ 0 ≤ (taylor z p).coeff j := by
  rw [signindicator18_deriv,mul_nonneg_iff_of_pos_left (by positivity)]

theorem signindicator18_zero (p : ℝ[X]) (j : ℕ) (z : ℝ) :
    signindicator18D p j z = 0 ↔ (taylor z p).coeff j = 0 := by
  rw [signindicator18_deriv,mul_eq_zero]
  exact or_iff_right (by positivity)

end Selection
