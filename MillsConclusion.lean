import MillsSigns

/-! Differential part of Lemma 10. -/
noncomputable section
open Real Set
namespace Selection

theorem gaussianOmega_deriv_range (x : ℝ) :
    -1 < deriv gaussianOmega x ∧ deriv gaussianOmega x < 0 := by
  rw [(gaussianOmega_deriv x).deriv]
  have hv := millsV_pos x
  unfold millsV millsL at hv
  exact ⟨by linarith,mul_neg_of_neg_of_pos (neg_neg_of_pos (millsL_pos x)) (gaussianOmega_pos x)⟩

theorem gaussianOmega_second (x : ℝ) :
    HasDerivAt (deriv gaussianOmega) (gaussianOmega x * millsQ x) x := by
  have h : deriv gaussianOmega = fun t => millsV t - 1 := by
    funext t
    rw [(gaussianOmega_deriv t).deriv,millsV,millsL]
    ring
  rw [h]
  exact (millsV_deriv x).sub_const 1

theorem gaussianOmega_second_pos (x : ℝ) : 0 < deriv (deriv gaussianOmega) x := by
  rw [(gaussianOmega_second x).deriv]
  exact mul_pos (gaussianOmega_pos x) (millsQ_pos x)

theorem gaussianOmega_log_deriv (x : ℝ) :
    HasDerivAt (fun t => log (gaussianOmega t)) (-millsL x) x := by
  have h := (gaussianOmega_deriv x).log (gaussianOmega_pos x).ne'
  rw [mul_div_cancel_right₀ _ (gaussianOmega_pos x).ne'] at h
  exact h

theorem millsL_strict : StrictMono millsL := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(millsL_deriv x).deriv]
  exact millsV_pos x

theorem gaussianOmega_log_strictConcave :
    StrictConcaveOn ℝ Set.univ (fun x => Real.log (gaussianOmega x)) := by
  apply StrictAnti.strictConcaveOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr fun x => (gaussianOmega_log_deriv x).continuousAt
  intro x y hxy
  rw [(gaussianOmega_log_deriv x).deriv,(gaussianOmega_log_deriv y).deriv]
  exact neg_lt_neg (millsL_strict hxy)

end Selection
