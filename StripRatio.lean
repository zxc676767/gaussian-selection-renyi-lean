import StripAnalytic

/-! Genuine complex representations for the two normal ratios. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

def stripOmega (z : ℂ) := (stripJet z)⁻¹
def stripL (z : ℂ) := stripJetOne z / stripJet z
def stripQ (z : ℂ) := stripL z^2 - (1 - stripL z * stripOmega z)

theorem strip_real_wave (f : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), stripWave f 0 0 t) = (↑(∫ t in Ioi (0:ℝ), f t) : ℂ) := by
  simp only [stripWave,zero_mul,ringTrace,Complex.ofReal_zero,Complex.exp_zero,one_mul]
  exact integral_ofReal

theorem strip_real_jet (x : ℝ) :
    (gaussianPDFReal 0 1 x : ℂ)*stripJet x = gaussianPhi x ∧
    (gaussianPDFReal 0 1 x : ℂ)*stripJetOne x = (millsL x : ℂ)*gaussianPhi x := by
  have h := strip_jet_scale x
  have h' := strip_one_scale x
  simp only [Complex.ofReal_re,Complex.ofReal_im,strip_real_wave,(strip_mass x).2,
    (strip_first x).2,Complex.ofReal_mul] at h h'
  exact ⟨h,h'⟩

theorem strip_omega_real (x : ℝ) : stripOmega x = gaussianOmega x := by
  have hf := (strip_real_jet x).1
  have hp := Complex.ofReal_ne_zero.mpr (gaussianPhi_pos x).ne'
  rw [stripOmega,gaussianOmega,Complex.ofReal_div,eq_div_iff hp,← hf]
  rw [mul_left_comm,inv_mul_cancel₀ (strip_jet_ne _ (by norm_num)),mul_one]

theorem strip_L_real (x : ℝ) : stripL x = millsL x := by
  obtain ⟨hf,hm⟩ := strip_real_jet x
  have hp := Complex.ofReal_ne_zero.mpr (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [stripL,div_eq_iff (strip_jet_ne _ (by norm_num))]
  apply mul_left_cancel₀ hp
  rw [hm,← hf]
  ring

theorem strip_Q_real (x : ℝ) : stripQ x = millsQ x := by
  rw [stripQ,strip_L_real,strip_omega_real,millsQ,millsV]
  simp only [Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_one]

theorem strip_wider {z : ℂ} (hz : |z.im| ≤ 1.26) :
    gaussianPhi z.re/5 ≤ gaussianPDFReal 0 1 z.re*‖stripJet z‖ ∧
    gaussianPDFReal 0 1 z.re*‖stripJetOne z‖ ≤ millsL z.re*gaussianPhi z.re := by
  have hp := gaussianPDFReal_pos 0 1 z.re one_ne_zero
  have he : ∀ w : ℂ, gaussianPDFReal 0 1 z.re * ‖w‖ = ‖(gaussianPDFReal 0 1 z.re : ℂ)*w‖ := by
    intro w
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [he,he (stripJetOne z),strip_jet_scale,strip_one_scale]
  constructor
  · have hh := stripWave_lower z.re z.im (millsL z.re)
    rw [strip_centered] at hh
    have hs' : z.im^2/2 * millsV z.re ≤ 4/5 := by
      have hm := mul_le_mul_of_nonneg_left (millsV_lt_one z.re).le
        (by positivity : 0 ≤ z.im^2/2)
      linarith only [hm,sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2]
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right hs' (gaussianPhi_pos z.re).le]) hh
  exact (stripWave_bound (f := fun u => u*stripD z.re u)
    (fun _ h => mul_nonneg (le_of_lt h) (stripD_pos _ _).le) _ _).trans_eq (strip_first z.re).2

theorem strip_jet_wide {z : ℂ} (hz : |z.im| ≤ 1.26) : stripJet z ≠ 0 := by
  intro he
  have h := (strip_wider hz).1
  rw [he,norm_zero,mul_zero] at h
  linarith [gaussianPhi_pos z.re]

theorem strip_ratio_bound {z : ℂ} (hz : |z.im| ≤ 1.26) :
    ‖stripOmega z‖ ≤ 5*gaussianOmega z.re ∧ ‖stripL z‖ ≤ 5*millsL z.re := by
  obtain ⟨h,hu⟩ := strip_wider hz
  have hp := gaussianPDFReal_pos 0 1 z.re one_ne_zero
  have hm := millsL_pos z.re
  have hj := norm_pos_iff.mpr (strip_jet_wide hz)
  constructor
  · rw [stripOmega,norm_inv,← one_div,div_le_iff₀ hj]
    apply le_of_mul_le_mul_right _ (gaussianPhi_pos z.re)
    calc
      1*gaussianPhi z.re ≤ 5*(gaussianPDFReal 0 1 z.re*‖stripJet z‖) := by linarith only [h]
      _ = _ := by rw [← gaussianPhi_mul_omega];ring
  rw [stripL,norm_div,div_le_iff₀ hj]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hu,mul_le_mul_of_nonneg_left h hm.le]

theorem strip_ratio_diff {z : ℂ} (hz : |z.im| ≤ 1.26) :
    DifferentiableAt ℂ stripOmega z ∧ DifferentiableAt ℂ stripL z ∧
    DifferentiableAt ℂ stripQ z := by
  have h : DifferentiableAt ℂ stripOmega z := (stripJet_diff z).inv (strip_jet_wide hz)
  have l : DifferentiableAt ℂ stripL z :=
    (stripJetOne_diff z).div (stripJet_diff z) (strip_jet_wide hz)
  exact ⟨h,l,(l.pow 2).sub ((differentiableAt_const _).sub (l.mul h))⟩

end Selection
