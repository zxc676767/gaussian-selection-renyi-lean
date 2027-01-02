import Run18AngleBoundMass
import Run18AngleBoundStationary

/-! An explicit angle exclusion from the entropy and the last group's total mass, including equality at log(K+L). -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {a b c β K L M r : ℝ}

theorem anglebound18_result (ha : 1 < α) (hk : 0 < K) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (hs : K*a+L*b+M*c=1)
    (he : K*a^α+L*b^α+M*c^α = exp ((1-α)*h)) (hh : h ≤ log (K+L))
    (hu : 0 < u) (hz : a^(α-1) - b^(α-1) - u*(a^(α-1)-c^(α-1)) = 0) :
    min (α-1) 1 * (M*c) < u := by
  have hm' := anglebound18_max ha hk hl hm hc hcb hba hs he
  have hi := (exp_le_exp.mpr (neg_le_neg hh)).trans hm'
  have hp := add_pos_of_pos_of_nonneg hk hl
  rw [exp_neg,exp_log hp] at hi
  apply anglebound18_stationary (sub_pos.mpr ha) hk _ hc hcb hba hs hu hz
  calc
    1 = (K+L) * (K+L)⁻¹ := (mul_inv_cancel₀ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hi hp.le

end Selection
