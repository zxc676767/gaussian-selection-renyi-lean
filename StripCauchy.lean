import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import ZoneHol

/-! Passing to a holomorphic integral from one bound on a slightly
larger rectangle. The derivative majorant follows from Cauchy's estimate. -/
noncomputable section
open MeasureTheory Set Metric Filter
namespace Selection

def stripWideBox (w : ℂ) := |w.re| ≤ 4 ∧ |w.im| ≤ 1.26

theorem strip_buffer {z w : ℂ} (hz : ringRect (-3) 3 (3/2) z) (hw : dist w z ≤ 0.01) :
    stripWideBox w := by
  rw [dist_eq_norm] at hw
  have he := abs_le.mp ((Complex.abs_re_le_abs (w-z)).trans hw)
  have hi := abs_le.mp ((Complex.abs_im_le_abs (w-z)).trans hw)
  rw [Complex.sub_re] at he
  rw [Complex.sub_im] at hi
  obtain ⟨h1,h2⟩ := zone_outer_rect hz
  rw [abs_le] at h1 h2
  unfold stripWideBox
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem strip_Cauchy {z u : ℂ} {F : ℂ → ℂ} {A : ℝ}
    (hz : ringRect (-3) 3 (3/2) z) (hu : u ∈ ball z 0.005)
    (hh : ∀ w : ℂ, stripWideBox w → DifferentiableAt ℂ F w ∧ ‖F w‖ ≤ A) :
    ‖deriv F u‖ ≤ A / 0.005 := by
  have hs (w : ℂ) (h : dist w u ≤ 0.005) : stripWideBox w :=
    strip_buffer hz ((dist_triangle w u z).trans (by linarith only [h,mem_ball.mp hu]))
  have hd : DifferentiableOn ℂ F (closedBall u 0.005) :=
    fun w hw => (hh w (hs w (mem_closedBall.mp hw))).1.differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<0.005)
    ⟨hd.mono ball_subset_closedBall,hd.continuousOn.mono closure_ball_subset_closedBall⟩ (fun w hw => (hh w (hs w (mem_sphere.mp hw).le)).2)

theorem strip_under_integral {z : ℂ} {μ : Measure ℝ} {F : ℂ → ℝ → ℂ} {W : ℝ → ℝ}
    (hz : ringRect (-3) 3 (3/2) z) (hi : Integrable W μ)
    (hc : ∀ w, stripWideBox w → AEStronglyMeasurable (F w) μ)
    (hm : AEStronglyMeasurable (fun t => deriv (fun w => F w t) z) μ)
    (hd : ∀ t w, stripWideBox w → DifferentiableAt ℂ (fun v => F v t) w ∧ ‖F w t‖ ≤ W t) :
    DifferentiableAt ℂ (fun w => ∫ t, F w t ∂μ) z ∧
    ‖∫ t, F z t ∂μ‖ ≤ ∫ t, W t ∂μ := by
  have hu (w : ℂ) (hw : w ∈ ball z 0.005) : stripWideBox w :=
    strip_buffer hz (by linarith only [mem_ball.mp hw])
  have h0 := strip_buffer hz (by norm_num : dist z z ≤ 0.01)
  have hf : Integrable (F z) μ :=
    hi.mono' (hc z h0) (ae_of_all _ fun t => (hd t z h0).2)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun w t => deriv (fun v => F v t) w)
    (bound := fun t => W t / 0.005) (x₀ := z) (μ := μ) (ε := 0.005) (by norm_num)
    (eventually_of_mem (ball_mem_nhds _ (by norm_num : (0:ℝ)<0.005))
      fun w hw => hc w (hu w hw)) hf hm
    (ae_of_all _ fun t _ hw => strip_Cauchy hz hw (hd t)) (hi.div_const _)
    (ae_of_all _ fun t w hw => (hd t w (hu w hw)).1.hasDerivAt)
  exact ⟨hh.2.differentiableAt,(norm_integral_le_integral_norm _).trans
    (integral_mono hf.norm hi fun t => (hd t z h0).2)⟩

end Selection
