import Run18LowBandMills
import Run18LowBandTilt

/-! One exponential dominates the normal hazard and the loss of a lower-tail factor on the full real line. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem scoreodds18_mills (t : ℝ) : gaussianOmega t ≤ exp (2-2*t) := by
  rcases le_total t 0 with ht|ht
  · have hh := lowband18_mills (neg_nonneg.mpr ht)
    rw [neg_neg] at hh
    linarith only [hh,ht,add_one_le_exp (2-2*t)]
  have hg : ga ≤ gaussianPhi t := by
    have h0 := lowband18_at_zero
    rw [gaussianOmega,div_le_iff₀ (gaussianPhi_pos _),one_mul,pdf_eq,wo] at h0
    norm_num at h0
    exact h0.trans (gaussianPhi_mono ht)
  rw [gaussianOmega,div_le_iff₀ (gaussianPhi_pos _),pdf_eq,wo,mul_comm ga]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (t-2)]))
    hg (by unfold ga; positivity) (exp_pos _).le

theorem scoreodds18_loss (ht : t ≤ y) : 1 - gaussianPhi y ≤ exp (2-2*t) := by
  have hh := gaussianPhi_exp_bound (-y)
  have hs := Real.exp_le_exp.mpr (show 2*(-y)+2 ≤ 2-2*t by linarith only [ht])
  linarith only [triad_phi_add_neg y,hh.trans hs]

end Selection
