import Upper17Shift
import Pg9Integral

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Selection

variable {w : ℝ → ℝ}

theorem upper17_integrable (hw : Integrable w) (f : Upper17Space) :
    Integrable (fun t => w t * (f t).re) := by
  have hm : AEStronglyMeasurable (fun t => (f t).re) volume := (Complex.continuous_re.comp f.continuous).aestronglyMeasurable
  apply (hw.norm.mul_const ‖f‖).mono' (hw.aestronglyMeasurable.mul hm)
  filter_upwards with t
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (le_trans (Real.norm_eq_abs _).le
    ((Complex.abs_re_le_abs (f t)).trans (f.norm_coe_le_norm t))) (norm_nonneg _)

def upper17Eval (hw : Integrable w) : Upper17Space →L[ℝ] ℝ :=
  let L : Upper17Space →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ t, w t * (f t).re
    map_add' := fun f g => by
      rw [←integral_add (upper17_integrable hw f) (upper17_integrable hw g)]
      simp only [BoundedContinuousFunction.add_apply,Complex.add_re,mul_add]
    map_smul' := fun c f => by
      simp only [RingHom.id_apply,smul_eq_mul,←integral_mul_left,
        BoundedContinuousFunction.smul_apply,Complex.smul_re,smul_eq_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring }
  L.mkContinuous (∫ t, ‖w t‖) (fun f => by
    rw [←integral_mul_right]
    exact norm_integral_le_of_norm_le (hw.norm.mul_const ‖f‖) (ae_of_all _ fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (le_trans (Real.norm_eq_abs _).le
        ((Complex.abs_re_le_abs (f t)).trans (f.norm_coe_le_norm t))) (norm_nonneg _)))

theorem upper17_eval (hw : Integrable w) (f : Upper17Space) :
    upper17Eval hw f = ∫ t, w t * (f t).re := rfl

theorem upper17_eval_pos (f : Upper17Space) (hf : ∀ t, 0 < (f t).re) :
    0 < upper17Eval (integrable_gaussianPDFReal 0 1) f := by
  have hg (t : ℝ) : 0 < gaussianPDFReal 0 1 t * (f t).re :=
    mul_pos (gaussianPDFReal_pos _ _ _ (by simp)) (hf t)
  rw [upper17_eval]
  apply lt_of_le_of_ne (integral_nonneg fun t => (hg t).le)
  intro he
  obtain ⟨t,ht⟩ := ((integral_eq_zero_iff_of_nonneg (fun t => (hg t).le)
    (upper17_integrable (integrable_gaussianPDFReal 0 1) f)).mp he.symm).exists
  exact (hg t).ne' ht

end Selection