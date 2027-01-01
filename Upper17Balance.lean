import Upper17Model
import Upper17Law

noncomputable section
open Real Set
namespace Selection

theorem upper17_balance {a b c A B C k l m α : ℝ}
    (ha : 1 < α) (hk : 0 < k) (hm : 0 < m) (hc : 0 < c) (h₁ : c ≤ b) (h₂ : b ≤ a)
    (h₃ : c < a) (hp : 0 < A) (hq : C < 0) (he : k*A+l*B+m*C=0) :
    0 < k*(A*α*a^(α-1)) + l*(B*α*b^(α-1)) + m*(C*α*c^(α-1)) := by
  have hba := Real.rpow_le_rpow (hc.le.trans h₁) h₂ (sub_pos.mpr ha).le
  have hcb := Real.rpow_le_rpow hc.le h₁ (sub_pos.mpr ha).le
  have h' : 0 < k*A*(a^(α-1)-b^(α-1)) + m*(-C)*(b^(α-1)-c^(α-1)) := by
    rcases h₁.eq_or_lt with rfl|h
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (mul_pos hk hp) (sub_pos.mpr (Real.rpow_lt_rpow hc.le h₃ (sub_pos.mpr ha))))
        (mul_nonneg (mul_pos hm (neg_pos.mpr hq)).le (sub_nonneg.mpr hcb))
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_pos hk hp).le (sub_nonneg.mpr hba))
      (mul_pos (mul_pos hm (neg_pos.mpr hq)) (sub_pos.mpr
        (Real.rpow_lt_rpow hc.le h (sub_pos.mpr ha))))
  refine (mul_pos (zero_lt_one.trans ha) h').trans_eq ?_
  linear_combination -α*b^(α-1)*he

end Selection