import Phase15Base
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Set Complex Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

theorem phase15_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → ℂ → ℂ} (h : ∀ t, Phase15Good (G t))
    (hi : ∀ z, Integrable (fun t => G t z) μ) : Phase15Good (fun z => ∫ t, G t z ∂μ) := by
  intro x
  have hc (z : ℂ) : Integrable (fun t => phase15W x z * G t z) μ :=
    (hi z).const_mul _
  let r := fun z t => (phase15W x z * G t z).re
  have hr (z : ℂ) : Integrable (r z) μ := (hc z).re
  have hb : Integrable (fun t => r (1/2) t+r (-(1/2)) t) μ :=
    (hr _).add (hr _)
  have ht : (∫ t, 5*(G t 0).re ∂μ) ≤ ∫ t, r I t+2*(r (1/2) t+r (-(1/2)) t) ∂μ :=
    integral_mono ((hi 0).re.const_mul 5) ((hr I).add (hb.const_mul 2)) (fun t => h t x)
  have real_int {f : X → ℂ} (hf : Integrable f μ) :
      (∫ t, (f t).re ∂μ) = (∫ t, f t ∂μ).re := integral_re hf
  have he (z : ℂ) : (∫ t, r z t ∂μ) = (phase15W x z * ∫ t, G t z ∂μ).re := by
    unfold r
    rw [real_int (hc z),integral_mul_left]
  rw [integral_add (hr I) (hb.const_mul 2),
    integral_mul_left,integral_mul_left,integral_add (hr (1/2)) (hr (-(1/2))),
    real_int (hi 0),he,he,he] at ht
  exact ht

def phase15Density (q t : ℝ) (z : ℂ) :=
  (gaussianPDFReal 0 1 t:ℂ)*phase15W (q*t) z

def phase15Shift (q : ℝ) (z : ℂ) := (q:ℂ)*z

def phase15Bias (q : ℝ) (z : ℂ) := exp ((phase15Shift q z)^2/2)

def phase15Cdf (q x : ℝ) (z : ℂ) := phase15Bias q z * gauss15Φ (x-phase15Shift q z)

theorem phase15_density (q t : ℝ) (z : ℂ) :
    phase15Density q t z = phase15Bias q z*gauss15φ (t-phase15Shift q z) := by
  rw [phase15Density,phase15W,←gauss15_density_real,phase15Bias]
  unfold gauss15φ phase15Shift
  rw [mul_assoc,←exp_add,mul_left_comm (exp _) _ (exp _),←exp_add,ofReal_mul]
  congr 2
  ring

theorem phase15_density_good {F : ℂ → ℂ} (h : Phase15Good F) (q t : ℝ) :
    Phase15Good (fun z => phase15Density q t z * F z) := by
  simpa only [phase15Density,mul_assoc] using
    (h.shift (q*t)).scale (gaussianPDFReal_nonneg 0 1 t)

theorem phase15_density_int (q : ℝ) (z : ℂ) :
    Integrable (fun t => phase15Density q t z) := by
  simp_rw [phase15_density]
  apply Integrable.const_mul
  have hi := ((integrable_gaussianPDFReal 0 1).comp_sub_right (phase15Shift q z).re).mul_const
    (Real.exp ((-(phase15Shift q z).im)^2/2))
  have hc : Continuous (fun t : ℝ => gauss15φ (t-phase15Shift q z)) := by
    unfold gauss15φ
    fun_prop
  refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [gauss15_density_mod,sub_re,sub_im,ofReal_re,ofReal_im,zero_sub]

end Selection