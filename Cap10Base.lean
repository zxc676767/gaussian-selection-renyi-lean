import Cap10Shape
import Cap10Mass
import MomentShortNumeric

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cap10_normal_sq :
    (∫ t, gaussianPDFReal 0 1 t * t^2) = 1 := by
  have hd (t : ℝ) : HasDerivAt (fun z => gaussianPDFReal 0 1 z*z)
      (gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t*t^2) t := by
    convert (standardPDF_deriv t).mul (hasDerivAt_id' t) using 1
    ring
  have hi := integrable_gaussianPDFReal 0 1
  have he := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hi.sub (pg9_normal 2)) (by simpa using pg9_normal 1)
  rw [integral_sub hi (pg9_normal 2),integral_gaussianPDFReal_eq_one 0 one_ne_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem cap10_normal : Cap10Law 0 (fun _ => 1) := by
  let p : ℝ → ℝ := fun _ => 1
  have he : osc9Density 0 p = gaussianPDFReal 0 1 := by
    funext t
    simp only [osc9Density,p,sub_zero,mul_one,mul_comm (gaussianOmega _),gaussianPhi_mul_omega]
  change Cap10Law 0 p
  refine ⟨le_rfl,monotone_const,fun _ => zero_le_one,?_,?_,?_⟩
  · intro a b c _ _ _
    simp [p]
  · rw [he,integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  have hi := integrable_gaussianPDFReal 0 1
  have hg := cap10_int (x := 0) le_rfl (p := p) monotone_const (fun _ => zero_le_one)
    ⟨1,by rintro _ ⟨t,rfl⟩;exact le_rfl⟩ pg9_L
  rw [cap10M,cap10Int,he]
  rw [he] at hg
  have hu : (∫ t, gaussianPDFReal 0 1 t*millsL t) ≤
      ∫ t, gaussianPDFReal 0 1 t*2 + gaussianPDFReal 0 1 t*t^2 := by
    apply integral_mono hg ((hi.mul_const 2).add (pg9_normal 2))
    intro t
    change gaussianPDFReal 0 1 t*millsL t ≤ gaussianPDFReal 0 1 t*2 + gaussianPDFReal 0 1 t*t^2
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
    rcases le_total t 0 with h|h
    · have hl := millsL_strict.monotone h
      rw [show millsL 0 = gaussianOmega 0 by simp [millsL]] at hl
      linarith only [hl,moment_short_zero,sq_nonneg t]
    unfold millsL
    nlinarith only [gaussianOmega_strictAnti.antitone h,moment_short_zero,sq_nonneg (t-1)]
  rw [integral_add (hi.mul_const 2) (pg9_normal 2),integral_mul_right,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero,cap10_normal_sq] at hu
  exact hu.trans (by norm_num)

end Selection
