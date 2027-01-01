import Run18BinaryOdds

/-! The signed difference between the normalized density and
the binary entropy has a single turning point. -/
noncomputable section
open Real Set ProbabilityTheory Filter
open scoped Topology
namespace Selection

def bin18C := log 2 * √(2*π)
def bin18H (p : ℝ) := -(p*log p) - (1-p)*log (1-p)
def bin18Gap (x : ℝ) :=
  bin18C * gaussianPDFReal 0 1 x + gaussianPhi x * log (gaussianPhi x) +
    gaussianPhi (-x) * log (gaussianPhi (-x))

theorem bin18_gap_d (x : ℝ) : HasDerivAt bin18Gap
    ((bin18Log x-bin18C*x) * gaussianPDFReal 0 1 x) x := by
  have hh (y : ℝ) := hasDerivAt_mul_log (gaussianPhi_pos y).ne'
  have ha := ((hh x).comp x (gaussianPhi_deriv x))
  have hb := (hh (-x)).comp x ((gaussianPhi_deriv (-x)).comp x (hasDerivAt_id' x).neg)
  have hc := ((standardPDF_deriv x).const_mul bin18C).add ha
  unfold bin18Gap
  convert hc.add hb using 1
  simp only [Function.comp_def,triad_pdf_even,bin18Log]
  ring

theorem bin18_gap_zero : bin18Gap 0 = 0 := by
  have hh : gaussianPhi 0 = 1/2 := by
    have h := triad_phi_add_neg 0
    rw [neg_zero] at h
    linarith
  have he : bin18C * gaussianPDFReal 0 1 0 = log 2 := by
    simp only [bin18C,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,exp_zero]
    field_simp
  rw [bin18Gap,neg_zero,hh,he,one_div,log_inv]
  ring

theorem bin18_gap_lim : Tendsto bin18Gap atTop (𝓝 0) := by
  have hg : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
    have hl : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
    have hh := (tendsto_exp_neg_atTop_nhds_zero.comp hl).const_mul (√(2*π))⁻¹
    change Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x) atTop (𝓝 0)
    simpa only [Function.comp_def,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
      neg_div,mul_zero] using hh
  have ha := (continuous_mul_log.tendsto 1).comp triad_Phi_top
  have hb := (continuous_mul_log.tendsto 0).comp triad_Phi_neg_limit
  simpa only [Function.comp_def,bin18Gap,log_one,mul_zero,zero_mul,add_zero] using
    ((hg.const_mul bin18C).add ha).add hb

theorem bin18_sign (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ bin18Gap x ∧
    (deriv bin18Gap x < 0 ↔ bin18Slope x < bin18C) ∧
    (0 < deriv bin18Gap x ↔ bin18C < bin18Slope x) := by
  have hp := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [(bin18_gap_d x).deriv,bin18Slope,div_lt_iff₀ hx,lt_div_iff₀ hx]
  refine ⟨(bin18_gap_d x).differentiableAt,?_,?_⟩
  · constructor
    · intro h
      have h' : (bin18Log x-bin18C*x) * gaussianPDFReal 0 1 x < 0 * gaussianPDFReal 0 1 x := by simpa only [zero_mul] using h
      exact sub_neg.mp ((mul_lt_mul_iff_of_pos_right hp).mp h')
    exact fun h => mul_neg_of_neg_of_pos (sub_neg.mpr h) hp
  exact (mul_pos_iff_of_pos_right hp).trans sub_pos

end Selection
