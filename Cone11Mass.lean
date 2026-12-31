import Inter11Ratio

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {p q x b : ℝ}

theorem cone11_cos (hp : 0 < p) (h2 : p ≤ 2) :
    exp (p/4)+1.02*exp (-(3*p/4)) ≤ 2.02 := by
  have h := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num)
  have he : exp (-1.5) ≤ 0.25 := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
    have ht := SharpGap.pade_exp 1.5
    exact le_trans (show _ ≤ 0.25*(SharpGap.num 1.5/SharpGap.den 1.5) by
      norm_num [SharpGap.num,SharpGap.den]) (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hc (a : ℝ) : exp (p/2*a) ≤ p/2*exp a+(1-p/2) := by
    have f := convexOn_exp.2 (mem_univ a) (mem_univ (0:ℝ)) (show 0 ≤ p/2 by positivity)
      (show 0 ≤ 1-p/2 by linarith only [h2]) (by ring : p/2+(1-p/2)=1)
    simpa only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] using f
  rw [show p/4=p/2*0.5 by ring,show -(3*p/4) = p/2*(-1.5) by ring]
  linarith only [hp,hc 0.5,hc (-1.5),mul_le_mul_of_nonneg_left h hp.le,
    mul_le_mul_of_nonneg_left he hp.le]

theorem cone11_floor (hp : 0 < p) (h2 : p ≤ 2) (hx : p ≤ 2*x)
    (hq : 4 ≤ q) (hb : 0 < b) (hn : b*exp p+b+b*exp (-q) = 1) :
    0.49 ≤ b*exp (1.5*x) := by
  have hq' : exp (-q) ≤ 0.02 := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 4
    rw [←exp_nat_mul,show ↑(4:ℕ)*(1:ℝ)=4 by norm_num] at he
    linarith only [he.trans (exp_le_exp.mpr hq)]
  have h := mul_le_mul_of_nonneg_right (cone11_cos hp h2) (exp_pos (3*p/4)).le
  rw [add_mul,mul_assoc,←exp_add,←exp_add,show p/4+3*p/4=p by ring,
    neg_add_cancel,exp_zero,mul_one] at h
  have hu : 3*p/4 ≤ 1.5*x := by linarith only [hx]
  linarith only [hn,mul_le_mul_of_nonneg_left h hb.le,
    mul_le_mul_of_nonneg_left hq' hb.le,mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) hb.le]

end Selection
