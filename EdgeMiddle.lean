import EdgeExp
noncomputable section
open Real
namespace Selection

theorem edge_mid_cost {β q y V Λ S : ℝ} (hβ : 0.1 ≤ β) (hβ' : β ≤ 1/4)
    (hq : 10.5 ≤ q) (hu : q ≤ 20) (hy : 0 < y) (hS : 0 < S) (hV' : 5 ≤ V)
    (hΛ : 0 < Λ) (he : β*y = Λ*(1-exp (-(β*q)))) (hV : y*V ≤ edgeH q)
    {r : ℝ} (hc : r*(edgeH q)^3 < 0.05*exp q) :
    r*(edgeH q)^2*(Λ*S) < exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) := by
  have hb : 0 < β := by linarith only [hβ]
  have h0 : 0 < V := by linarith
  have hz : 18 ≤ edgeH q := le_trans (by linarith : 18 ≤ q+7.51) (le_max_left _ _)
  have hH : 0 < edgeH q := by linarith
  let A := 0.05 * exp (β*q) / edgeH q
  have hak : A*edgeH q = 0.05 * exp (β*q) := div_mul_cancel₀ _ hH.ne'
  have ha : 0 < A := by unfold A; positivity
  have hA : (1+A)*β*y*V ≤ exp (β*q)-1 := by
    have hs := edge_H_strong hq hu hβ
    have hh := mul_le_mul_of_nonneg_right hβ hH.le
    have hcv := mul_le_mul_of_nonneg_left hV (show 0 ≤ (1+A)*β by positivity)
    linarith only [hcv,hs,hh,hz,hak,mul_le_mul_of_nonneg_left hβ' (mul_pos ha hH).le]
  have hL : (1+A)*Λ*V ≤ exp (β*q) := by
    apply le_of_mul_le_mul_left _ (mul_pos hb hy)
    have ht : β*y*exp (β*q) = Λ*(exp (β*q)-1) := by
      rw [he,mul_assoc,sub_mul,← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hA hΛ.le]
  have hA' : A*(Λ*S) ≤ S*exp (β*q)/V - Λ*S := by
    rw [le_sub_iff_add_le,le_div_iff₀ h0]
    linarith only [mul_le_mul_of_nonneg_left hL hS.le]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hA' (exp_pos _).le)
  rw [← mul_assoc (exp _) A]
  apply mul_lt_mul_of_pos_right _ (mul_pos hΛ hS)
  apply lt_of_mul_lt_mul_right _ hH.le
  rw [mul_assoc (exp _),hak,mul_left_comm (exp _),← exp_add,show (1-β)*q+β*q=q by ring]
  linarith only [hc]

theorem edge_mid_uniform {q β x y p U S W : ℝ} (hb : 0.1 ≤ β) (hu : q ≤ 20)
    (hx : 0 < x) (hy : 3.65 ≤ y) (hx' : x ≤ 0.1) (hW : 0 < W)
    (hxw : W*(exp (β*p)-1) = x) (hyw : W*(1-exp (-(β*q))) = y)
    (hU : U*x ≤ p) (hS : S ≤ U+x) : S ≤ 2.5 := by
  have hb0 : 0 < β := by linarith
  have hy0 : 0 < y := by linarith
  have hlow : 0.13 ≤ exp (-2) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    have ha := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2
    rw [← exp_nat_mul] at ha
    norm_num at ha
    linarith
  have he : 1-exp (-(β*q)) ≤ 8.7*β := by
    by_cases h : 0.12 ≤ β
    · linarith only [h,exp_pos (-(β*q))]
    have h1 := mul_le_mul hlow (add_one_le_exp (-(β*q)- -2))
      (by linarith only [mul_le_mul_of_nonneg_left hu hb0.le,h]) (exp_pos _).le
    rw [← exp_add,add_sub_cancel] at h1
    linarith only [h1,hb,mul_le_mul_of_nonneg_left hu hb0.le]
  have hw : 3.65 ≤ 8.7*(W*β) := by
    linarith only [hy,hyw,mul_le_mul_of_nonneg_left he hW.le]
  have ht : W*β*U ≤ 1 := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [hxw,mul_le_mul_of_nonneg_left hU (mul_pos hW hb0).le,
      mul_le_mul_of_nonneg_left (add_one_le_exp (β*p)) hW.le]
  by_contra! h
  linarith only [ht,hw,mul_lt_mul_of_pos_left (show 2.4 < U by linarith only [h,hS,hx'])
    (mul_pos hW hb0)]

theorem edge_mid_contra {x y S H F D : ℝ} (hx : x ≤ 0.1) (hy : 3.65 ≤ y)
    (hs : S ≤ 2.5) (hh : 5*y ≤ H) (hd : 1 ≤ D) (hf : 0.55*H^2*D < F)
    (hu : F ≤ 4/9*(x+2*y)+(4*59/27+1/8+4*S/9)*y^2) : False := by
  linarith only [hx,hy,hf,hu,pow_le_pow_left₀ (show 0 ≤ 5*y by linarith) hh 2,
    mul_le_mul_of_nonneg_right hs (sq_nonneg y),mul_le_mul_of_nonneg_left hd (sq_nonneg H),
    mul_le_mul_of_nonneg_right hy (show 0 ≤ y by linarith)]

end Selection
