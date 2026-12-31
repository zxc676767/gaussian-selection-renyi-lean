import Sharp10Slope

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open ProbabilityTheory MeasureTheory

theorem triad11_decay {x : ℝ} (hx : 0 ≤ x) :
    gaussianOmega x * exp (x^2/2) ≤ 1 := by
  have he : gaussianPDFReal 0 1 x * exp (x^2/2) = gaussianPDFReal 0 1 0 := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  have h0 : gaussianOmega 0 ≤ 1 := by nlinarith only [short_omega_zero.2]
  unfold gaussianOmega at h0 ⊢
  rw [div_mul_eq_mul_div,he,div_le_iff₀ (gaussianPhi_pos x),one_mul]
  rw [div_le_iff₀ (gaussianPhi_pos 0),one_mul] at h0
  exact h0.trans (gaussianPhi_mono hx)

theorem triad11_tail {x : ℝ} (hx : 4 ≤ x) :
    (x+2)*(x+1)^2 ≤ 2*exp (x^2/2) := by
  have hp : 0 < x := by linarith only [hx]
  have h1 : 3*x/4 ≤ exp (x^2/8) := by
    linarith only [add_one_le_exp (x^2/8),mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ x-2 by linarith only [hx])]
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(x^2/8) = x^2/2 by push_cast;ring] at h2
  have h3 := mul_le_mul (show x+2 ≤ 3*x/2 by linarith only [hx])
    (pow_le_pow_left₀ (by positivity) (show x+1 ≤ 5*x/4 by linarith only [hx]) 2)
    (by positivity) (by positivity)
  linarith only [h2,h3,mul_nonneg (sub_nonneg.mpr hx) (pow_pos hp 3).le,pow_pos hp 3]

theorem triad11_G_size (x : ℝ) : |sharp10G x| ≤ 2 := by
  have h0 : gaussianOmega 0 ≤ 1 := by nlinarith only [short_omega_zero.2]
  have hp := add_pos (millsL_pos x) (gaussianOmega_pos x)
  have hv := millsV_pos x
  have hw := millsV_lt_one x
  rw [sharp10G_eq,abs_le]
  constructor
  · linarith only [mul_pos hp (gaussianOmega_second_pos x),sq_nonneg (2*millsV x-1)]
  apply sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hw.le)) |>.trans
  rcases le_total x 0 with hn|hn
  · have hL : millsL x ≤ 1 := by
      unfold millsL
      have he := gaussianOmega_affine_bound x
      rw [abs_of_nonpos hn] at he
      linarith only [he,h0]
    have hv' := sub_pos.mp hv
    linarith only [mul_le_mul_of_nonneg_left (gaussianOmega_second_lt_millsL x).le hp.le,
      hv',pow_le_pow_left₀ (millsL_pos x).le hL 2]
  have hsum := sharp10_sum x
  rw [abs_of_nonneg hn] at hsum
  rcases le_total x 4 with hm|hm
  · linarith only [mul_le_mul_of_nonneg_left (gaussianOmega_second_lt_third x).le hp.le,
      hsum,hm]
  have hw' := (gaussianOmega_strictAnti.antitone hn).trans h0
  have hL : millsL x ≤ x+1 := by unfold millsL;linarith only [hw']
  have hQ : deriv (deriv gaussianOmega) x ≤ gaussianOmega x*(x+1)^2 := by
    rw [(gaussianOmega_second x).deriv]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ hv.le).trans
      (pow_le_pow_left₀ (millsL_pos x).le hL 2)) (gaussianOmega_pos x).le
  linarith only [mul_le_mul hsum hQ (gaussianOmega_second_pos x).le (by positivity),
    mul_le_mul_of_nonneg_left (triad11_tail hm) (gaussianOmega_pos x).le,triad11_decay hn]

theorem triad11_GD_size (x : ℝ) : |deriv sharp10G x| ≤ 5 + 2*|x| := by
  have h1 : |2*millsV x-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [millsV_pos x,millsV_lt_one x]
  rw [(sharp10G_deriv x).deriv]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (gaussianOmega_second_pos x),
    abs_of_pos (add_pos (millsL_pos x) (gaussianOmega_pos x))]
  linarith only [mul_le_mul h1 (gaussianOmega_second_lt_third x).le
    (gaussianOmega_second_pos x).le (by norm_num),mul_le_mul (sharp10_sum x)
      (triad11_G_size x) (abs_nonneg _) (by positivity)]

end Selection
