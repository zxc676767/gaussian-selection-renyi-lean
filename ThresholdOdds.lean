import ThresholdForms

noncomputable section
open Real Selection Set
namespace SharpGap

def logOdds (d : ℝ) := log (gaussianPhi (d/√2) / gaussianPhi (-(d/√2)))
def cubic (d : ℝ) := d * (2 / √π) * (1+11*d^2/600)

theorem logOdds_d (d : ℝ) :
    HasDerivAt logOdds ((gaussianOmega (d/√2)+gaussianOmega (-(d/√2))) / √2) d := by
  have hd := (hasDerivAt_id' d).div_const (√2)
  have h1 := ((gaussianPhi_deriv _).comp d hd).log (gaussianPhi_pos _).ne'
  have h2 := ((gaussianPhi_deriv _).comp d hd.neg).log (gaussianPhi_pos _).ne'
  have he : logOdds = fun t => log (gaussianPhi (t/√2)) - log (gaussianPhi (-(t/√2))) :=
    funext fun _ => log_div (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne'
  rw [he]
  convert h1.sub h2 using 1
  simp only [Function.comp_def, gaussianOmega]
  ring

theorem cubic_d (d : ℝ) :
    HasDerivAt cubic ((2/√π) * (1+11*d^2/200)) d := by
  convert (((hasDerivAt_id' d).mul_const (2/√π)).mul
    (((((hasDerivAt_id' d).pow 2).const_mul 11).div_const 600).const_add 1)) using 1
  ring

theorem logOdds_far (d : ℝ) : d/2 ≤ deriv logOdds d := by
  rw [(logOdds_d _).deriv]
  have hs : 0 < √(2:ℝ) := by positivity
  have he : d/2 = d/√2/√2 := by rw [div_div, Real.mul_self_sqrt (by norm_num)]
  rw [he]
  apply div_le_div_of_nonneg_right _ hs.le
  have h := millsL_pos (-(d/√2))
  unfold millsL at h
  linarith [gaussianOmega_pos (d/√2)]

theorem logOdds_tail {d : ℝ} (hd : 9/2 ≤ d) :
    logOdds (9/2) + (d^2-(9/2)^2)/4 ≤ logOdds d := by
  have hf (x : ℝ) : HasDerivAt (fun t => logOdds t - t^2/4) (deriv logOdds x - x/2) x := by
    convert ((logOdds_d x).differentiableAt.hasDerivAt.sub
      (((hasDerivAt_id' x).pow 2).div_const 4)) using 1
    ring
  have hm : Monotone (fun t => logOdds t - t^2/4) :=
    monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt)
      (fun t => by rw [(hf t).deriv]; exact sub_nonneg.mpr (logOdds_far t))
  linarith [hm hd]

theorem ga_scale : 4*ga / √2 = 2/√π := by
  have hp := pi_pos
  unfold ga
  rw [Real.sqrt_mul (by norm_num)]
  field_simp
  linarith [congrArg (fun t => t * √π) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

theorem omega_pair_lb (x : ℝ)
    (hb : 4*gaussianPhi x*gaussianPhi (-x)*(1+zo x) ≤ wo x) :
    4*ga*(1+zo x) ≤ gaussianOmega x+gaussianOmega (-x) := by
  have hp := gaussianPhi_pos x
  have hn := gaussianPhi_pos (-x)
  unfold gaussianOmega
  rw [triad_pdf_even,pdf_eq,div_add_div _ _ hp.ne' hn.ne',
    le_div_iff₀ (mul_pos hp hn), mul_comm (gaussianPhi x) (ga * wo x), ← mul_add, add_comm (gaussianPhi (-x)), triad_phi_add_neg]
  have hga : 0 < ga := by unfold ga; positivity
  linarith [mul_le_mul_of_nonneg_left hb hga.le]

end SharpGap
