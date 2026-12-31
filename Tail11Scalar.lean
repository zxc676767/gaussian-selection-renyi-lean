import Tail11Cancel
import Tail11Growth

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {q β x y A d : ℝ}

theorem tail11_rise (hq : 9 ≤ q) (hu : β ≤ 0.25) :
    850*(1+(3*q/4-6.75)) ≤ exp ((1-β)*q) := by
  have hh : (850:ℝ) ≤ exp 6.75 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 27
    rw [←exp_nat_mul] at h ⊢
    norm_num at h ⊢
    linarith only [h]
  refine le_trans ?_ (exp_le_exp.mpr
    (show 6.75+(3*q/4-6.75) ≤ (1-β)*q by
      linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ q by linarith only [hq])]))
  rw [exp_add,add_comm 1]
  exact mul_le_mul hh (add_one_le_exp _) (by linarith only [hq]) (exp_pos _).le

theorem tail11_exclude (hq : 9 ≤ q) (hq' : q ≤ 16) (hu : β ≤ 0.25)
    (hx : 0 < x) (hx0 : x ≤ 0.1) (hy : 0 < y) (hy0 : y ≤ 0.51*q)
    (hd : d ≤ 0.30*x) (hA : 0.03 < A)
    (ht : exp ((1-β)*q)*A ≤ (1+y/x*(2+1.76*q))*d) : False := by
  have hq0 : 0 < q := by linarith only [hq]
  have hh := ht.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hid : (1+y/x*(2+1.76*q))*(0.30*x) = 0.30*(x+y*(2+1.76*q)) := by
    field_simp
    ring
  rw [hid] at hh
  have hv := mul_le_mul_of_nonneg_left (tail11_rise hq hu) (by norm_num : (0:ℝ) ≤ 0.03)
  linarith only [hh,hv,hq,hq',hx0,mul_lt_mul_of_pos_left hA (exp_pos ((1-β)*q)),
    mul_le_mul_of_nonneg_right hy0 (show 0 ≤ 2+1.76*q by positivity),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq')]

end Selection
