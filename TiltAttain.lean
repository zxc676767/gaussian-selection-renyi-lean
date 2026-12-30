import TiltEnvelope

/-! The endpoint value at zero bounds the minimizing interval explicitly. -/
noncomputable section
open Real Set
namespace Selection

theorem tiltEnv_attained (v : ℝ) : ∃ b : ℝ, 0 ≤ b ∧ tiltEnv v = tiltPair v b := by
  let B := v + 2 * gaussianOmega v
  have hv := millsL_pos v
  unfold millsL at hv
  have hB : 0 ≤ B := by unfold B; linarith [gaussianOmega_pos v]
  have hw : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  have hc : Continuous (tiltPair v) := by
    unfold tiltPair
    exact ((continuous_const.mul (hw.comp (continuous_const.sub continuous_id))).add
      (continuous_const.mul (hw.comp (continuous_const.add (continuous_const.mul
        continuous_id))))).div_const _
  obtain ⟨b,hb,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hB) hc.continuousOn
  refine ⟨b,hb.1,le_antisymm (tiltEnv_le v hb.1) (le_tiltEnv ?_)⟩
  intro t ht
  rcases le_total t B with h|h
  · exact isMinOn_iff.mp hm t ⟨ht,h⟩
  refine (isMinOn_iff.mp hm 0 (left_mem_Icc.mpr hB)).trans ?_
  unfold tiltPair
  apply div_le_div_of_nonneg_right _ (gaussianOmega_pos v).le
  rw [sub_zero,mul_zero,add_zero]
  have hl := millsL_pos (v-t)
  unfold millsL at hl
  unfold B at h
  linarith [gaussianOmega_pos (v+2*t)]

end Selection

