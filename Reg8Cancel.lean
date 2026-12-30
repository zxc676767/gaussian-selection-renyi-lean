import NearExtremaRegular

/-! Cancellation for arbitrary positive order increment. -/
noncomputable section
open Real Set
namespace Selection

theorem reg8_cancel {β p q x y S U D A B m K : ℝ}
    (hb : 0 < β) (hb' : β ≤ 1/4) (hx : 0 < x) (hy : 0 < y)
    (hU : 0 < U) (hu : U ≤ S) (hm : 1 ≤ m) (hd : 1 ≤ D)
    (hK : 0 ≤ K) (hp : 9/8*x ≤ p) (hU' : U*x ≤ p) (hp' : p ≤ U*x + x^2/2)
    (hpS : p ≤ S*x) (hS : S*x ≤ p + x^2/2)
    (htrap : x*(S+U)-2*p ≤ K*x^3/6)
    (hD : D*(exp (β*p)-1) = β*x*S) (hB : B = S*exp (β*(-p))/U-D)
    (hmin : exp ((1-β)*q)*A + (y/x)^2*exp (-((1-β)*p))*B ≤ (1+y/x)^2*(D-1)/m) :
    exp ((1-β)*q)*A ≤ 4/9*(x+2*y)+(4*K/27+1/8+4*S/9)*y^2 := by
  have hp0 := (mul_pos hU hx).trans_le hU'
  obtain ⟨h₁,h₂⟩ :=
    edge_cancel_difference hb hb' hx hU hu hK hp hU' hp' hS htrap hD hB
  have h₃ := edge_cancel_weight hb hb' hx hp0 hK hpS h₁ h₂
  have hdiv : (1+y/x)^2*(D-1)/m ≤ (1+y/x)^2*(D-1) := by
    simpa only [div_one] using
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg (1+y/x)) (sub_nonneg.mpr hd))
        zero_lt_one hm
  have ht : exp ((1-β)*q)*A ≤
      (1+2*(y/x))*(D-1) + (y/x)^2*(D-1-exp (-((1-β)*p))*B) := by
    linarith only [hmin.trans hdiv]
  refine ht.trans ((add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg (y/x)))).trans_eq ?_)
  field_simp
  ring

theorem reg8_smooth {n : ℕ} {u c : Fin n → ℝ} {x b : ℝ}
    (hu : Law u) (hb : 0 < b) (hJ : gaussianJ u c (-x) = b) :
    ∀ t ∈ Icc 0 x, deriv (deriv (gaussianM u c)) t ≤ 1/b + 3*gaussianM u c x := by
  intro t ht
  have hlt : b ≤ gaussianJ u c (-t) :=
    hJ.symm.trans_le ((gaussianJ_strictMono hu c).monotone (neg_le_neg ht.2))
  have h3 : deriv (deriv (deriv (gaussianJ u c))) (-t) / gaussianJ u c (-t) ≤ 1/b := by
    apply le_trans _ (one_div_le_one_div_of_le hb hlt)
    apply div_le_div_of_nonneg_right _ (hb.trans_le hlt).le
    exact (gaussianJ_third_cuts hu c (-t)).le.trans
      ((short_third_cap_le u c (-t)).trans (by norm_num))
  have hm := gaussianM_pos hu c t
  have hM := (gaussianM_increasing hu c).monotone ht.2
  have hc := mul_lt_mul_of_pos_left (gaussianM_deriv_lt_one hu c t) hm
  rw [gaussianM_second_formula hu]
  linarith only [h3,hM,hc,pow_pos hm 3]

theorem reg8_growth {b β q x y S : ℝ} (hb : 0.1 ≥ β) (hq : 32 ≤ q)
    (hs : S ≤ q) (hx : x ≤ 2*S) (hy : y^2 ≤ 4*q) (ha : 1/b ≤ exp (q/8)) :
    4/9*(x+2*y)+(4*(1/b+3*S)/27+1/8+4*S/9)*y^2 < 1/3*exp ((1-β)*q) := by
  let A := exp (q/8)
  have hq0 : 0 < q := by linarith only [hq]
  have hA : q/8 + 1 ≤ A := add_one_le_exp _
  have hA1 : 1 ≤ A := by linarith only [hA,hq]
  have hA0 := zero_lt_one.trans_le hA1
  change 1/b ≤ A at ha
  have hcost : 4*(1/b+3*S)/27+1/8+4*S/9 ≤ 8*A := by linarith only [hA,hs,ha,hq]
  have hcost' := mul_le_mul hcost hy (sq_nonneg _) (show 0 ≤ 8*A by positivity)
  have hy' : y ≤ q := by
    linarith only [hy,sq_nonneg (y-3),hq]
  have hE : A * (3000*(q/2)^2) ≤ exp ((1-β)*q) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (reg_micro_growth (by norm_num : (0.1:ℝ) ≤ 0.1) (show 16 ≤ q/2 by linarith only [hq])) hA0.le)
    unfold A
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hb hq0.le,hq0])
  linarith only [hcost',hx,hs,hy',hE,hq0,mul_le_mul_of_nonneg_right hA1 hq0.le,
    mul_le_mul_of_nonneg_right hq (mul_pos hA0 hq0).le]

end Selection
