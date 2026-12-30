import EdgeActual

/-! The stationarity relation bounds both the lower displacement y and
the product of this displacement with the initial score. -/
noncomputable section
open Real
namespace Selection

theorem edge_product {x y β p q U W : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hb : 0 < β) (hW : 0 < W)
    (hxw : W*(exp (β*p)-1) = x) (hyw : W*(1-exp (-(β*q))) = y)
    (hU : U*x ≤ p) : β*y*U < 1 := by
  have hw : y < W := by linarith only [hyw,mul_pos hW (exp_pos (-(β*q)))]
  have ht : β*(U*x) ≤ exp (β*p)-1 := by
    linarith only [mul_le_mul_of_nonneg_left hU hb.le,add_one_le_exp (β*p)]
  apply lt_of_mul_lt_mul_right _ hx.le
  linarith only [mul_le_mul_of_nonneg_left ht hy.le,
    show y*(exp (β*p)-1) < x from
      (mul_lt_mul_of_pos_right hw (pos_of_mul_pos_right (hx.trans_eq hxw.symm) hW.le)).trans_eq hxw]

theorem edge_high_bounds {x y β p q U W : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hb : 0.22 ≤ β) (hW : 0 < W)
    (hxw : W*(exp (β*p)-1) = x) (hyw : W*(1-exp (-(β*q))) = y)
    (hp : 9/8*x ≤ p) (hU : U*x ≤ p) :
    y ≤ 4.041 ∧ (x ≤ 0.11 → 3.75 ≤ x+y → U ≤ 1.25) := by
  have hb' : 0 < β := by linarith only [hb]
  have hr := edge_product hx hy hb' hW hxw hyw hp
  have hr' := edge_product hx hy hb' hW hxw hyw hU
  have hh := mul_le_mul_of_nonneg_right hb hy.le
  refine ⟨by linarith only [hr,hh],?_⟩
  intro hu hl
  by_contra! h
  linarith only [hr',hh,hu,hl,mul_lt_mul_of_pos_left h (mul_pos hb' hy)]

theorem edge_high_exp {z : ℝ} (h : 2.31 ≤ z) : 3.7*z ≤ exp z-1 := by
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (show (2.71:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 2
  rw [← exp_nat_mul] at hh
  norm_num at hh
  have ht := mul_le_mul hh (add_one_le_exp (z-2)) (by linarith) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at ht
  linarith only [ht,h]

theorem edge_high_pass {β q y V x m : ℝ} (hb : 0.22 ≤ β) (hb' : β ≤ 1/4)
    (hq : 10.5 ≤ q) (hx : 0.11 ≤ x) (hy : 0 < y) (hy' : y ≤ 4.041)
    (hm : 2 ≤ m) (hV : y*V ≤ q + y^2/2) : edgePass β q (y/x) m y V := by
  have hq0 : 0 < q := by linarith only [hq]
  have hb0 : 0 < β := by linarith only [hb]
  have hx0 : 0 < x := by linarith only [hx]
  have h1 : 2.31 ≤ β*q := by
    linarith only [hq,mul_le_mul_of_nonneg_right hb hq0.le]
  have h2 : 7.875 ≤ (1-β)*q := by
    linarith only [hq,mul_le_mul_of_nonneg_right hb' hq0.le]
  refine ⟨1,1,Or.inr rfl,?_,?_⟩
  · have h3 : y*V ≤ 1.85*q := by
      linarith only [hV,hq,pow_le_pow_left₀ hy.le hy' 2]
    linarith only [mul_le_mul_of_nonneg_left h3 hb0.le,edge_high_exp h1]
  have h4 : 2200 ≤ exp ((1-β)*q) := by
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
      (show (2.71:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 8
    rw [← exp_nat_mul] at hc
    norm_num at hc
    have ht := mul_le_mul hc (add_one_le_exp ((1-β)*q-8)) (by linarith) (exp_pos _).le
    rw [← exp_add,add_sub_cancel] at ht
    linarith only [ht,h2]
  have hr : y/x ≤ 37 := (div_le_iff₀ hx0).mpr (by linarith)
  have hr0 : 0 ≤ y/x := (div_pos hy hx0).le
  have hd := div_le_div_of_nonneg_left (sq_nonneg (1+y/x)) (by norm_num) hm
  rw [mul_one,mul_one]
  linarith only [hd,pow_le_pow_left₀ hr0 hr 2,
    pow_le_pow_left₀ (by positivity) (show 1+y/x ≤ 38 by linarith only [hr]) 2,h4]

end Selection
