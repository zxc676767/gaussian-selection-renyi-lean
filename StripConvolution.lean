import StripCauchy
import MomentZoneReference

/-! A closed-rectangle extension of real, truncated convolutions. -/
noncomputable section
open Set MeasureTheory
namespace Selection

def stripConv (G : ℝ → ℝ) (F : ℂ → ℂ) (w : ℂ) (t : ℝ) : ℂ :=
  G t * F (t-w)

theorem stripConv_deriv {G : ℝ → ℝ} {F : ℂ → ℂ} {w : ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ F (t-w)) :
    HasDerivAt (fun z => stripConv G F z t) (G t * (deriv F (t-w)*(-1))) w :=
  (hf.hasDerivAt.comp w ((hasDerivAt_id' w).const_sub (t:ℂ))).const_mul _

theorem stripConv_hol {G f W : ℝ → ℝ} {F : ℂ → ℂ}
    (hG : Continuous G)
    (hr : ∀ t : ℝ, F t = f t)
    (hF : ∀ z, |z.im| ≤ 1.26 → DifferentiableAt ℂ F z)
    (hb : ∀ t w, stripWideBox w → ‖stripConv G F w t‖ ≤ W t)
    (hi : Integrable W) (hn : ∀ t, 0 ≤ W t)
    (hc : (∫ t, W t) ≤ 10^6) (s : Set ℝ) :
    ZoneHol (fun y => ∫ t in s, G t * f (t-y)) (10^6) := by
  have hd (t : ℝ) (w : ℂ) (hw : stripWideBox w) : DifferentiableAt ℂ F (t-w) := by
    apply hF
    simpa using hw.2
  refine ⟨fun w => ∫ t in s, stripConv G F w t,?_,?_⟩
  · intro z hz
    have h0 := strip_buffer hz (by norm_num : dist z z ≤ 0.01)
    have hh (w : ℂ) (hw : stripWideBox w) : Continuous (stripConv G F w) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have ht : ContinuousAt (fun v : ℝ => (v:ℂ)-w) t := by fun_prop
      have hk : ContinuousAt (fun v : ℝ => F (v-w)) t :=
        (hd t w hw).continuousAt.comp (f := fun v : ℝ => (v:ℂ)-w) ht
      exact (Complex.continuous_ofReal.comp hG).continuousAt.mul hk

    have hm : Measurable (fun t => deriv (fun w => stripConv G F w t) z) := by
      have he : (fun t => deriv (fun w => stripConv G F w t) z) =
          fun t : ℝ => (G t : ℂ) * (deriv F (t-z)*(-1)) :=
        funext fun t => (stripConv_deriv (G := G) (hd t z h0)).deriv
      rw [he]
      exact (Complex.continuous_ofReal.comp hG).measurable.mul
        (((measurable_deriv F).comp
        (Complex.continuous_ofReal.measurable.sub measurable_const)).mul measurable_const)
    have he := strip_under_integral (F := stripConv G F) (μ := volume.restrict s)
      hz hi.integrableOn (fun w hw => (hh w hw).aestronglyMeasurable)
      hm.aestronglyMeasurable (fun t w hw =>
        ⟨(stripConv_deriv (G := G) (hd t w hw)).differentiableAt,hb t w hw⟩)
    exact ⟨he.1,he.2.trans ((setIntegral_le_integral hi (ae_of_all _ hn)).trans hc)⟩
  intro y _
  simp only [stripConv,← Complex.ofReal_sub,hr,← Complex.ofReal_mul]
  exact integral_ofReal

end Selection
