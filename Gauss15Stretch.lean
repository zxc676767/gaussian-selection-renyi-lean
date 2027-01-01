import Gauss15Norm
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
open Complex Set
namespace Selection

theorem gauss15_exp_chord {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Real.exp (1.15^2/2*s^2) ≤ 1+s := by
  have he := convexOn_exp.2 (mem_univ 0) (mem_univ (Real.log 2))
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  have ht : 1.15^2/2*s^2 ≤ s*Real.log 2 := by
    have hl : 1.15^2/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hl hs.1,hs.1,hs.2]
  exact (Real.exp_le_exp.mpr ht).trans (by linarith only [he])

theorem gauss15_tight {z : ℂ} (hz : |z.im| ≤ 1.15) :
    1+scoreNormalConst*|z.im| ≤ 0.42*(2*Real.sqrt Real.pi) := by
  have hp : 1.76 ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    linarith only [Real.pi_gt_d20]
  have hc : scoreNormalConst ≤ 0.41 := by
    have h : 2.45 ≤ Real.sqrt (2*Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith only [Real.pi_gt_d20]
    exact (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)
  linarith only [hp,mul_le_mul hc hz (_root_.abs_nonneg _) (by norm_num)]

theorem gauss15_edge_step {a b : ℂ} (h : Gauss15Zone a b)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖gauss15Edge (gauss15Step a s) (gauss15Step b s)‖ ≤ 0.42*(1+s) := by
  let x := gauss15Step a s
  let y := gauss15Step b s
  let z := (2*y-x)/(Real.sqrt 6:ℂ)
  have ha : x.im = a.im*s := by simp [x,gauss15Step]
  have hb : y.im = b.im*s := by simp [y,gauss15Step]
  have hi : z.im = (2*b.im-a.im)*s/Real.sqrt 6 := by
    unfold z
    rw [div_ofReal_im,sub_im,mul_im,ha,hb]
    norm_num
    ring
  have hu : x.im^2/4+z.im^2/2 ≤ 1.15^2/2*s^2 := by
    rw [ha,hi,div_pow,Real.sq_sqrt (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right h.2.2.2.le (sq_nonneg s)]
  have hz : |z.im| ≤ 1.15 := by
    have ht : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x.im]
  have hl : (-(x^2)/4).re+z.im^2/2 ≤ 1.15^2/2*s^2 := by
    rw [div_ofNat_re,neg_re,pow_two,mul_re]
    linarith only [hu,sq_nonneg x.re]
  have he : Real.exp (-(x^2)/4).re * Real.exp (z.im^2/2) ≤ 1+s := by
    rw [←Real.exp_add]
    exact (Real.exp_le_exp.mpr hl).trans (gauss15_exp_chord hs)
  have hc := (gauss15_cdf_bound z).trans (mul_le_mul_of_nonneg_right
    (gauss15_tight hz) (Real.exp_pos _).le)
  change ‖gauss15Edge x y‖ ≤ _
  unfold gauss15Edge
  rw [norm_mul,gauss15_norm_exp,norm_div,norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,
    _root_.abs_of_nonneg (Real.sqrt_nonneg _),←mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg Real.pi)]

end Selection