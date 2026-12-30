import Unif8Cost

noncomputable section
open Real Set
namespace Selection
variable {β x y q S V Λ : ℝ}

theorem curve9_exp (hb : β ≤ 1/250) (hq : 20 ≤ q) :
    200000*q^2 ≤ exp ((1-β)*q) := by
  have hq0 : 0 < q := by linarith
  have hs : q/10 ≤ exp (q/20) := by
    linarith only [(profile_tiny_exp (show 0 < q/20 by positivity)).1,
      sq_nonneg (q/20-1)]
  have he : (20000000:ℝ) ≤ exp 17 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 17
    rw [← exp_nat_mul] at ht
    norm_num at ht
    linarith only [ht]
  have h := mul_le_mul he (mul_le_mul hs hs (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le
  rw [← exp_add,← exp_add] at h
  have hl := h.trans (exp_le_exp.mpr (show 17 + (q/20 + q/20) ≤ (1-β)*q by
    linarith only [hq,mul_le_mul_of_nonneg_right hb hq0.le]))
  linarith only [hl]

theorem curve9_growth (hb : 0 < β) (hb' : β ≤ 1/250)
    (hq : 0.005 ≤ β*q) (hq1 : 20 ≤ q)
    (hS : β*S^2 ≤ 3) (hx : x ≤ 2*S) (hy : y^2 ≤ 4*q) :
    4/9*(x+2*y)+(4*(29/6)/27+1/8+4*S/9)*y^2 <
      1/10001*exp ((1-β)*q) := by
  have hq0 : 0 < q := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hq) hb.le
  have hsq : S^2 ≤ 600*q := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hS,hq]
  have hs : S ≤ 6*q := by
    linarith only [hsq,hq1,sq_nonneg (S-110)]
  have hy' : y ≤ q := by
    linarith only [hy,sq_nonneg (y-3),hq1]
  have hh : 4*(29/6)/27+1/8+4*S/9 ≤ 3*q := by linarith only [hs,hq1]
  have hh' := mul_le_mul hh hy (sq_nonneg _) (show 0 ≤ 3*q by positivity)
  linarith only [curve9_exp hb' hq1,hh',hs,hx,hy',hq1,mul_le_mul_of_nonneg_right hq1 hq0.le]

theorem curve9_jump (hb : 0 < β) (hy : 0 < y) (hS : 0 < S)
    (hV : 0 < V) (hΛ : 0 < Λ) (hD : 1 ≤ Λ*S)
    (he : β*y = Λ*(1-exp (-(β*q))))
    (ha : 0.0001*(β*y*V) ≤ exp (β*q)-1-β*y*V) :
    1/10001*exp ((1-β)*q) ≤ exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) := by
  have hL : 1.0001*Λ*V ≤ exp (β*q) := by
    apply le_of_mul_le_mul_left _ (mul_pos hb hy)
    have ht : β*y*exp (β*q) = Λ*(exp (β*q)-1) := by
      rw [he,mul_assoc,sub_mul,← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left ha hΛ.le]
  rw [mul_comm (1/10001:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [le_sub_iff_add_le,le_div_iff₀ hV]
  linarith only [mul_le_mul_of_nonneg_left hL hS.le,mul_le_mul_of_nonneg_right hD hV.le,hV]

end Selection
