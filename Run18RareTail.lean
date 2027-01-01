import Run18FloorRough
import MillsSigns

noncomputable section
open Real Set ProbabilityTheory
namespace Selection

def rare18L (d : ℝ) := √(-2*log d)
variable {d : ℝ}

theorem rare18_scale (hd : d ∈ Ioo (0:ℝ) 1) :
    0 < rare18L d ∧ (rare18L d)^2 = -2*log d ∧ exp (-(rare18L d)^2/2) = d := by
  have hp := log_neg hd.1 hd.2
  have he : 0 < -2*log d := mul_pos_of_neg_of_neg (by norm_num) hp
  refine ⟨sqrt_pos.mpr he,sq_sqrt he.le,?_⟩
  rw [rare18L,sq_sqrt he.le,show -(-2*log d)/2 = log d by ring,exp_log hd.1]

theorem rare18_mills {x : ℝ} (hx : 0 ≤ x) :
    rare18L (gaussianPhi (-x)) ≤ gaussianOmega (-x)+3 := by
  let u := gaussianOmega (-x)
  have hp : 0 < u := gaussianOmega_pos _
  have hd : x ≤ u := by
    have h := millsL_pos (-x)
    unfold millsL at h
    unfold u
    linarith only [h]
  have hg : 0 < u*√(2*π) := by positivity
  have he : gaussianPhi (-x)*(u*√(2*π)) = exp (-x^2/2) := by
    unfold u
    rw [←mul_assoc,gaussianPhi_mul_omega,barrier18_pdf,neg_sq,barrier18C]
    rw [mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]
  have hm := congrArg log he
  rw [log_mul (gaussianPhi_pos _).ne' hg.ne',log_exp] at hm
  have hl := (log_le_sub_one_of_pos hg).trans (sub_le_self _ zero_le_one)
  change rare18L _ ≤ u+3
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [hm,hl,mul_le_mul_of_nonneg_left floor18_normal.1 hp.le,
    pow_le_pow_left₀ hx hd 2]

theorem rare18_profile {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (hh : 1/2 ≤ b) :
    (1-b)*(rare18L (1-b)-3) ≤ bin18G b := by
  obtain ⟨x,rfl⟩ := bin18_inverse hb
  have hz : (1:ℝ)/2 = gaussianPhi 0 := by
    have h := triad_phi_add_neg 0
    rw [neg_zero] at h
    linarith only [h]
  have hx := gaussianPhi_strict.le_iff_le.mp (hz.ge.trans hh)
  rw [show 1-gaussianPhi x = gaussianPhi (-x) by linarith only [triad_phi_add_neg x],
    bin18_profile,←triad_pdf_even x,←gaussianPhi_mul_omega]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (rare18_mills hx)) (gaussianPhi_pos _).le

end Selection
