import Gauss15Vertical
import Gauss15Zone
import Gauss15Pack

noncomputable section
open Complex
namespace Selection

theorem gauss15_energy {a b : ℂ} (h : Gauss15Zone a b) :
    a.im^2/4 + ((2*b-a)/(Real.sqrt 6:ℂ)).im^2/2 < 1.15^2/2 := by
  have hi : ((2*b-a)/(Real.sqrt 6:ℂ)).im = (2*b.im-a.im)/Real.sqrt 6 := by
    rw [div_ofReal_im,sub_im,mul_im]
    norm_num
  rw [hi,div_pow,Real.sq_sqrt (by norm_num)]
  linarith only [h.2.2.2]

theorem gauss15_prefactor {z : ℂ} (hz : |z.im| ≤ 1.15) :
    1+scoreNormalConst*|z.im| ≤ Real.sqrt Real.pi := by
  have hp : 1.6 ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    linarith only [Real.pi_gt_three]
  have hc : scoreNormalConst ≤ 1/2 := by
    have h : 2 ≤ Real.sqrt (2*Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith only [Real.pi_gt_three]
    exact one_div_le_one_div_of_le (by norm_num) h
  linarith only [hp,mul_le_mul hc hz (_root_.abs_nonneg _) (by norm_num)]

theorem gauss15_edge_bound {a b : ℂ} (h : Gauss15Zone a b) : ‖gauss15Edge a b‖ ≤ 1 := by
  let z := (2*b-a)/(Real.sqrt 6:ℂ)
  have hh : a.im^2/4+z.im^2/2 < 1.15^2/2 := gauss15_energy h
  have hz : |z.im| ≤ 1.15 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a.im]
  have hl : (-(a^2)/4).re + z.im^2/2 ≤ Real.log 2 := by
    rw [div_ofNat_re,neg_re,pow_two,mul_re]
    linarith only [hh,sq_nonneg a.re,Real.log_two_gt_d9]
  have he : Real.exp (-(a^2)/4).re * Real.exp (z.im^2/2) ≤ 2 := by
    rw [←Real.exp_add]
    exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log (by norm_num))
  have hc := (gauss15_cdf_bound z).trans (mul_le_mul_of_nonneg_right
    (gauss15_prefactor hz) (Real.exp_pos _).le)
  unfold gauss15Edge
  rw [norm_mul,gauss15_norm_exp,norm_div,norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,
    _root_.abs_of_nonneg (Real.sqrt_nonneg _),←mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg Real.pi)]

theorem gauss15_opposite {a b : ℂ} (h : Gauss15Zone a b) :
    Gauss15Zone (b-a) (-a) := by
  unfold Gauss15Zone
  rw [show -a-(b-a) = -b by ring,neg_re,neg_re,abs_neg,abs_neg]
  refine ⟨h.2.2.1,h.1,h.2.1,?_⟩
  rw [sub_im,neg_im]
  linarith only [h.2.2.2]

end Selection