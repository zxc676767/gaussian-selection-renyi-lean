import Run18AngleBoundRatio

/-! A stationary three-level gap ratio strictly exceeds a fixed fraction of the last group's total probability. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {a b c β K L M r : ℝ}

theorem anglebound18_stationary (hβ : 0 < β) (hk : 0 < K) (ha : 1 ≤ (K+L)*a)
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (hs : K*a+L*b+M*c=1)
    (hu : 0 < u) (he : a^β - b^β - u*(a^β-c^β) = 0) :
    min β 1 * (M*c) < u := by
  have hb := hc.trans hcb
  have hp := hb.trans hba
  have ht := anglebound18_power hβ (div_pos hb hp) (div_le_one_of_le₀ hba.le hp.le)
  have hg := mul_lt_mul_of_pos_left (anglebound18_gap hk ha hb hba hs)
    (lt_min hβ zero_lt_one)
  refine (hg.trans_le ht).trans ?_
  rw [Real.div_rpow hb.le hp.le,sub_lt_comm,lt_div_iff₀ (by positivity : 0 < a^β)]
  have hz : 0 < u*c^β := by positivity
  linarith

end Selection
