import NearExtremaRegular

/-! The large branch of the normalized endpoint equation. -/
noncomputable section
open Real Set
namespace Selection

theorem reg8_separate {z : ℝ} (hl : 0.045 ≤ z)
    (h : (1-exp (-z))^2 ≤ z/25) : 3 < z := by
  have hz : 0 < z := by linarith only [hl]
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp z) (exp_pos (-z)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hu
  have he : z ≤ (1-exp (-z)) * (1+z) := by linarith only [hu]
  have hs := pow_le_pow_left₀ hz.le he 2
  rw [mul_pow] at hs
  have hi := hs.trans (mul_le_mul_of_nonneg_right h (sq_nonneg (1+z)))
  have hi' : z ≤ (1+z)^2/25 := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [hi]
  by_contra! h3
  linarith only [hi',hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h3)]

theorem reg8_scale {β S q y Λ : ℝ} (hb : 0 < β)
    (hs : β*S^2 ≤ 0.01)
    (hl : 0.045 ≤ β*q) (hyq : y^2 ≤ 4*q)
    (hD : 1 ≤ Λ*S) (he : β*y = Λ*(1-exp (-(β*q)))) : 3 < β*q := by

  have hu : 0 ≤ 1-exp (-(β*q)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (by linarith only [hl]))
  have h1 : 1-exp (-(β*q)) ≤ β*y*S := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hD hu]
  apply reg8_separate hl
  apply le_trans (pow_le_pow_left₀ hu h1 2)
  have h2 := mul_le_mul hs (mul_le_mul_of_nonneg_left hyq hb.le)
    (mul_nonneg hb.le (sq_nonneg y)) (by norm_num)
  linarith only [h2]

theorem reg8_exp_four {z : ℝ} (hz : 3 ≤ z) : 4*z ≤ exp z-1 := by
  have he : (18:ℝ) ≤ exp 3 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
    rw [← exp_nat_mul] at ht
    norm_num at ht
    linarith only [ht]
  have hi := mul_le_mul he (add_one_le_exp (z-3)) (by linarith only [hz]) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at hi
  linarith only [hz,hi]

theorem reg8_cost {β q y S V Λ : ℝ} (hb : 0 < β)
    (hz : 3 ≤ β*q) (hy : 0 < y) (hS : 0 < S)
    (hV : 0 < V) (hΛ : 0 < Λ) (hD : 1 ≤ Λ*S)
    (he : β*y = Λ*(1-exp (-(β*q))) ) (hyV : y*V ≤ 3*q) :
    1/3*exp ((1-β)*q) ≤ exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) := by
  have hg : 4/3*β*y*V ≤ exp (β*q)-1 := by
    linarith only [reg8_exp_four hz,mul_le_mul_of_nonneg_left hyV hb.le]
  have hL : 4/3*Λ*V ≤ exp (β*q) := by
    apply le_of_mul_le_mul_left _ (mul_pos hb hy)
    have ht : β*y*exp (β*q) = Λ*(exp (β*q)-1) := by
      rw [he,mul_assoc,sub_mul,← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hg hΛ.le]
  rw [mul_comm (1/3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [le_sub_iff_add_le,le_div_iff₀ hV]
  linarith only [mul_le_mul_of_nonneg_left hL hS.le,mul_le_mul_of_nonneg_right hD hV.le]

end Selection

