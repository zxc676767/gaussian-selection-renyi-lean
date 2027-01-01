import Run18BinaryChord

/-! Sharp Gaussian binary entropy comparison, with all equality cases. -/
noncomputable section
open Real Set ProbabilityTheory
namespace Selection

def bin18Lambda := 1/(√π * log 2)

theorem bin18_lambda : 0 < bin18Lambda :=
  one_div_pos.mpr (mul_pos (by positivity) (Real.log_pos (by norm_num)))

theorem bin18_scale : bin18Lambda * bin18C = √2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [bin18Lambda,bin18C,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

theorem bin18_at (x : ℝ) :
    √2 * bin18G (gaussianPhi x) ≤ bin18Lambda * bin18H (gaussianPhi x) ∧
    (√2 * bin18G (gaussianPhi x) = bin18Lambda * bin18H (gaussianPhi x) ↔
      gaussianPhi x = 1/2) := by
  have hz : gaussianPhi 0 = 1/2 := by
    have h := triad_phi_add_neg 0
    rw [neg_zero] at h
    linarith
  rw [bin18_profile,←bin18_scale,mul_assoc,←hz,gaussianPhi_strict.injective.eq_iff,
    mul_le_mul_iff_of_pos_left bin18_lambda,mul_right_inj' bin18_lambda.ne']
  exact bin18_pdf x

theorem bin18_chord {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    √2 * bin18G p ≤ bin18Lambda * bin18H p ∧
    (√2 * bin18G p = bin18Lambda * bin18H p ↔ p = 0 ∨ p = 1/2 ∨ p = 1) := by
  rcases hp.1.eq_or_lt with h|h
  · rw [←h];norm_num [bin18G,bin18H]
  rcases hp.2.eq_or_lt with e|e
  · rw [e];norm_num [bin18G,bin18H]
  obtain ⟨x,hx⟩ := bin18_inverse (p := p) ⟨h,e⟩
  have hh := bin18_at x
  rw [hx] at hh
  simp only [h.ne',e.ne,or_false,false_or]
  exact hh

end Selection
