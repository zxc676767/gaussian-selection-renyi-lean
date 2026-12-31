import Cone11Pair
import Inter11Ratio

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {x y p q b : ℝ}

theorem cone11_mass {n : ℕ} {u c : Fin n → ℝ} {i j k : Fin n}
    (hp : Law u) (hi : 0 < u i) (hj : 0 < u j) (hk : 0 < u k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi' : c i = c j+y+x) (hk' : c k = c j+y) :
    gaussianJ u c (c j) ≤ 0.0504*exp (6.561-1.5*x-3*y) := by
  have h1 : 1.414 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs : 1.76 ≤ 1.5*√2 := by linarith only [h1]
  have h2 : 0.4/1.5 * (0.4/(1.5*√2)) ≤ 0.0504 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h1]
  have ha := cone11_shift ((1.5-y)/√2) (by positivity) hs cone11_omega
  refine (cone11_pair hp hi hj hk hij hik hjk hi' hk').trans
    ((mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_)
  rw [mul_mul_mul_comm,←exp_add]
  refine mul_le_mul h2 (exp_le_exp.mpr ?_) (exp_pos _).le (by norm_num)
  have he : 1.5*√2*((1.5-y)/√2) = 1.5*(1.5-y) := by field_simp;ring
  rw [he,mul_pow (1.5:ℝ),sq_sqrt (by norm_num)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.36)
    (show 0.36 ≤ 1.5*√2-1.76 by linarith only [h1]) 2]

theorem cone11_compare (hl : 0.49 ≤ b*exp (1.5*x))
    (hu : b*exp (-q) ≤ 0.0504*exp (6.561-1.5*x-3*y)) :
    3*y ≤ q + 4.3 := by
  have hz := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.261) (by norm_num)
  have ht : exp 0.261 ≤ 1.301 := by linarith only [hz]
  have hm : 0.0504*exp 2.261 ≤ 0.49 := by
    have h := mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2)
      ht (exp_pos _).le (by positivity)
    rw [←exp_nat_mul,←exp_add,show ↑(2:ℕ)*(1:ℝ)+0.261 = 2.261 by norm_num] at h
    linarith only [h]
  have ht' := mul_le_mul_of_nonneg_right (hm.trans hl) (exp_pos (-q-1.5*x)).le
  rw [mul_assoc,←exp_add,mul_assoc b,←exp_add,show 1.5*x+(-q-1.5*x) = -q by ring] at ht'
  have he := exp_le_exp.mp (le_of_mul_le_mul_left (ht'.trans hu) (by norm_num))
  linarith only [he]

end Selection
