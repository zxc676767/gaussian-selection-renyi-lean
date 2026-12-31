import Tail11Ratio
import Tail11Growth

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {q p x y β Λ b : ℝ}

theorem tail11_offset (hq : 9 ≤ q) (hb : 0.47 ≤ b)
    (hc : b*exp (-q) ≤ (0.4/1.75)^2 * exp (3*1.75^2-2*1.75*y)) :
    3.5*y ≤ q+7.03 ∧ y ≤ 0.51*q := by
  have ht := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.16) (by norm_num)
  have ht' : exp 0.16 ≤ 1.174 := by linarith only [ht]
  have hh : (0.4/1.75)^2 * exp 2.16 ≤ b := by
    have hh' := mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2)
      ht' (exp_pos _).le (by positivity)
    rw [←exp_nat_mul,←exp_add,show ↑(2:ℕ)*(1:ℝ)+0.16 = 2.16 by norm_num] at hh'
    linarith only [hb,hh']
  have h := (mul_le_mul_of_nonneg_right hh (exp_pos (-q)).le).trans hc
  rw [mul_assoc,←exp_add] at h
  have hk := exp_le_exp.mp (le_of_mul_le_mul_left h (by norm_num))
  constructor <;> linarith only [hk,hq]

theorem tail11_secant (hq : 9 ≤ q) (hy : y ≤ 0.51*q) (hx : 0 < x)
    (hb : 0 < β) (hl : 0 < Λ) (hp : exp (β*p)-1 ≤ 1.16*β*x)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q)))) :
    1.15 ≤ β*q := by
  have ht : 1 ≤ 1.16*Λ := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hx)
    linarith only [hx',mul_le_mul_of_nonneg_left hp hl.le]
  let z := β*q
  have hz : 0 < z := mul_pos hb (by linarith only [hq])
  have he : exp (-1.15) ≤ 0.319 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [tail11_grow (show (1.15:ℝ) ≤ 1.15 by norm_num)]
  by_contra! hbad
  have hh := convexOn_exp.2 (mem_univ (-1.15:ℝ)) (mem_univ (0:ℝ))
    (show 0 ≤ z*100/115 by positivity) (show 0 ≤ 1-z*100/115 by unfold z;linarith only [hbad])
    (by ring : z*100/115 + (1-z*100/115) = 1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
    show z*100/115*(-1.15) = -z by ring] at hh
  have hu : 0.592*z ≤ 1-exp (-z) := by
    linarith only [hh,mul_le_mul_of_nonneg_left he hz.le,hz]
  have hh' := mul_le_mul_of_nonneg_left hu hl.le
  change β*y = Λ*(1-exp (-z)) at hy'
  have hyz : β*y ≤ 0.51*z := by
    unfold z;linarith only [mul_le_mul_of_nonneg_left hy hb.le]
  linarith only [hy',hh',hyz,hz,mul_le_mul_of_nonneg_right ht hz.le]

end Selection
