import TiltEnvelope

/-! Tangent certificates for the lower staircase of the four-factor
envelope. The variance inequality for the Gaussian score places the
minimum inside the search interval at every grid point. -/
noncomputable section
open Real
namespace Selection

def tiltNumerator (v b : ℝ) :=
  2*gaussianOmega (v-b) + 2*gaussianOmega (v+2*b)

theorem tiltNumerator_deriv (v b : ℝ) :
    HasDerivAt (tiltNumerator v)
      (2*millsL (v-b)*gaussianOmega (v-b) -
        4*millsL (v+2*b)*gaussianOmega (v+2*b)) b := by
  have h₁ := (gaussianOmega_deriv (v-b)).comp b ((hasDerivAt_id' b).const_sub v)
  have h₂ := (gaussianOmega_deriv (v+2*b)).comp b
    (((hasDerivAt_id' b).const_mul 2).const_add v)
  convert (h₁.const_mul 2).add (h₂.const_mul 2) using 1
  unfold millsL
  ring

theorem tiltNumerator_tangent (v b t : ℝ) :
    tiltNumerator v b + deriv (tiltNumerator v) b * (t-b) ≤ tiltNumerator v t := by
  rw [(tiltNumerator_deriv v b).deriv]
  have h₁ := long_omega_tangent (v-b) (v-t)
  have h₂ := long_omega_tangent (v+2*b) (v+2*t)
  rw [(gaussianOmega_deriv _).deriv] at h₁ h₂
  unfold tiltNumerator millsL
  linarith only [h₁,h₂]

theorem tiltNumerator_lower {v b t B : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ B) (ht : 0 ≤ t) (ht' : t ≤ B) :
    tiltNumerator v b - B*|deriv (tiltNumerator v) b| ≤ tiltNumerator v t := by
  have hd : |t-b| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := mul_le_mul_of_nonneg_left hd (abs_nonneg (deriv (tiltNumerator v) b))
  rw [← abs_mul] at h
  linarith only [(abs_le.mp h).1, tiltNumerator_tangent v b t]

theorem tiltEnv_step {v b B L : ℝ} (hb : 0 ≤ b) (hb' : b ≤ B)
    (hcert : L*gaussianOmega v ≤ tiltNumerator v b - B*|deriv (tiltNumerator v) b|)
    (htail : 0 ≤ deriv (tiltNumerator v) B ∨
      L*gaussianOmega v ≤ 2*gaussianOmega (v-B)) :
    L ≤ tiltEnv v := by
  apply le_tiltEnv
  intro t ht
  rw [tiltPair, le_div_iff₀ (gaussianOmega_pos _)]
  change L*gaussianOmega v ≤ tiltNumerator v t
  rcases le_total t B with h|h
  · exact hcert.trans (tiltNumerator_lower hb hb' ht h)
  rcases htail with hd | he
  · apply (hcert.trans (tiltNumerator_lower hb hb' (hb.trans hb') le_rfl)).trans
    exact (le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.mpr h))).trans
      (tiltNumerator_tangent v B t)
  have hw := gaussianOmega_strictAnti.antitone (sub_le_sub_left h v)
  unfold tiltNumerator
  linarith only [he,hw,gaussianOmega_pos (v+2*t)]

theorem tiltEnv_step_auto {v b B L : ℝ} (hb : 0 ≤ b) (hb' : b ≤ B)
    (hv : v^2 + 4 ≤ B^2)
    (hcert : L*gaussianOmega v ≤ tiltNumerator v b - B*|deriv (tiltNumerator v) b|) :
    L ≤ tiltEnv v := by
  apply tiltEnv_step hb hb' hcert
  right
  have hzero := hcert.trans (tiltNumerator_lower hb hb' le_rfl (hb.trans hb'))
  simp only [tiltNumerator, sub_zero, mul_zero, add_zero] at hzero
  have hvar := millsV_pos v
  unfold millsV millsL at hvar
  have hsq : (v+2*gaussianOmega v)^2 < B^2 := by linarith only [hvar,hv]
  have hu : v+2*gaussianOmega v < B := by
    by_contra! h
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ (hb.trans hb') h 2)
  have hl := millsL_pos (v-B)
  unfold millsL at hl
  linarith only [hzero,hu,hl]

theorem tiltEnv_step_four {v b L : ℝ} (hv : -2 ≤ v) (hv' : v ≤ 3)
    (hb : 0 ≤ b) (hb' : b ≤ 4)
    (hcert : L*gaussianOmega v ≤ tiltNumerator v b - 4*|deriv (tiltNumerator v) b|) :
    L ≤ tiltEnv v := by
  apply tiltEnv_step_auto hb hb' _ hcert
  linarith only [hv',mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hv')]

end Selection
