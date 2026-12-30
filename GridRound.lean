import MillsBase

/-! Rounding a reciprocal from a signed approximation with a positive
integer scale. No division involving an interval of unknown sign. -/
noncomputable section
namespace Selection

theorem grid_round {T A B P w l u : ℝ} (ht : 0 < T) (hw : 0 < w)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hval : A = P*T+B) (h : |w⁻¹-P| ≤ 1/10^11)
    (hb : l * (10^11 * A + T) ≤ 10^20 * T + l * (10^11 * B))
    (hc : 10^20 * T + u * (10^11 * B + T) ≤ u * (10^11 * A)) :
    l / 10^9 ≤ w ∧ w ≤ u / 10^9 := by
  rw [hval] at hb hc
  have hp : l * (P+1/10^11) ≤ 10^9 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [hb]
  have hq : 10^9 ≤ u * (P-1/10^11) := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [hc]
  have hr := (mul_le_mul_of_nonneg_left (show w⁻¹ ≤ P+1/10^11 by linarith [(abs_le.mp h).2]) hl).trans hp
  have hs := hq.trans (mul_le_mul_of_nonneg_left (show P-1/10^11 ≤ w⁻¹ by linarith [(abs_le.mp h).1]) hu)
  rw [← div_eq_mul_inv,div_le_iff₀ hw] at hr
  rw [← div_eq_mul_inv,le_div_iff₀ hw] at hs
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    linarith only [hr]
  rw [le_div_iff₀ (by norm_num)]
  linarith only [hs]

end Selection
