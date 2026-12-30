import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

open Set
namespace Selection

theorem spot_slope {F : ℝ → ℝ} {θ : ℝ} (hd : Differentiable ℝ F)
    (ha : StrictAnti (deriv F)) (hb : ∀ t, θ < deriv F t ∧ deriv F t < 1)
    {a b : ℝ} (h : a < b) : θ < slope F a b ∧ slope F a b < 1 := by
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope' F h hd.continuous.continuousOn hd.differentiableOn
  rw [← he]
  exact ⟨(hb b).1.trans (ha hu.2),(ha hu.1).trans (hb a).2⟩

theorem spot_slope_shift {F : ℝ → ℝ} (hd : Differentiable ℝ F)
    (ha : StrictAnti (deriv F)) {a b c d : ℝ} (h : a < b) (h' : c < d)
    (hac : a < c) (hbd : b < d) : slope F c d < slope F a b := by
  have hf := ha.strictConcaveOn_univ_of_deriv hd.continuous
  have had := h.trans hbd
  apply lt_trans (b := slope F a d)
  · rw [slope_comm F c d,slope_comm F a d,slope_def_field,slope_def_field]
    exact hf.secant_strict_mono (mem_univ d) (mem_univ a) (mem_univ c) had.ne h'.ne hac
  rw [slope_def_field,slope_def_field]
  exact hf.secant_strict_mono (mem_univ a) (mem_univ b) (mem_univ d) h.ne' had.ne' hbd

end Selection
