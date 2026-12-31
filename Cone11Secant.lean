import Cone11Gaps
import Tail11Growth

noncomputable section
open Real Set
namespace Selection
variable {p q x y β Λ z : ℝ}

theorem cone11_exp : (3.003:ℝ) ≤ exp 1.1 := by
  have he := mul_le_mul exp_one_gt_d9.le (SharpGap.pade_exp 0.1)
    (show 0 ≤ SharpGap.num 0.1/SharpGap.den 0.1 by norm_num [SharpGap.num,SharpGap.den])
    (exp_pos _).le
  rw [←exp_add,show (1:ℝ)+0.1 = 1.1 by norm_num] at he
  exact le_trans (by norm_num [SharpGap.num,SharpGap.den]) he

theorem cone11_grow (hz : 1.1 ≤ z) :
    (1.82+0.7*(z-1.1))*z ≤ exp z-1 := by
  have h1 := cone11_exp
  have h2 : 1+(z-1.1)+(z-1.1)^2/2 ≤ exp (z-1.1) := by
    rcases hz.eq_or_lt with rfl|h
    · norm_num
    exact (rank_exp_quadratic (sub_pos.mpr h)).le
  have hh := mul_le_mul h1 h2 (by linarith only [hz,sq_nonneg (z-1.1)]) (exp_pos _).le
  rw [←exp_add,show 1.1+(z-1.1) = z by ring] at hh
  linarith only [hh,hz,sq_nonneg (z-1.1)]

theorem cone11_secant (hq : 7.7 ≤ q) (hy : y ≤ 0.52*q) (hx : 0 < x)
    (hb : 0 < β) (hl : 0 < Λ) (hp : exp (β*p)-1 ≤ 1.16*β*x)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q)))) :
    1.1 ≤ β*q := by
  have ht : 1 ≤ 1.16*Λ := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hx)
    linarith only [hx',mul_le_mul_of_nonneg_left hp hl.le]
  let z := β*q
  have hz : 0 < z := mul_pos hb (by linarith only [hq])
  have he : exp (-1.1) ≤ 0.334 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [cone11_exp]
  by_contra! hbad
  have hh := convexOn_exp.2 (mem_univ (-1.1:ℝ)) (mem_univ (0:ℝ))
    (show 0 ≤ z*100/110 by positivity) (show 0 ≤ 1-z*100/110 by unfold z;linarith only [hbad])
    (by ring : z*100/110 + (1-z*100/110) = 1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,
    show z*100/110*(-1.1) = -z by ring] at hh
  have hu : 0.605*z ≤ 1-exp (-z) := by
    linarith only [hh,mul_le_mul_of_nonneg_left he hz.le,hz]
  have hh' := mul_le_mul_of_nonneg_left hu hl.le
  change β*y = Λ*(1-exp (-z)) at hy'
  have hyz : β*y ≤ 0.52*z := by
    unfold z;linarith only [mul_le_mul_of_nonneg_left hy hb.le]
  linarith only [hy',hh',hyz,hz,mul_le_mul_of_nonneg_right ht hz.le]

end Selection
