import Cert8Ode
import Cert8Tail

/-! Certified approximation for the reciprocal Gaussian score on
the whole interval of evaluation. -/
noncomputable section
namespace Selection

theorem cert8_inv_error {x : ℝ} (hx : |x| ≤ 23) :
    |gridInv x - cert8Inv 2400 x| ≤ 1/10^115 := by
  apply cert8_ode (cert8_inv_init 2400) _ hx
  intro t ht
  refine ⟨_,cert8_inv_deriv 2400 t,?_⟩
  rw [abs_mul]
  have h : |cert8Seed 2400 * gridLast 0 2400 t + gridLast 1 2400 t| ≤ 37/10^280 := by
    apply le_trans (abs_add _ _)
    rw [abs_mul]
    have hm := mul_le_mul (cert8_seed 2400)
      (cert8_grid_tail 0 (Or.inl rfl) ht) (abs_nonneg _) (by norm_num)
    linarith only [hm,cert8_grid_tail 1 (Or.inr rfl) ht]
  exact (mul_le_mul ht h (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Selection
