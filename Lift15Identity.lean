import Lift15Kernel
import Shift15Real
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open Complex Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

def lift15Pair (q r s a b : ℝ) (z : ℂ) :=
  gauss15P ((a:ℂ)+((q-r:ℝ):ℂ)*z) ((b:ℂ)+((q-s:ℝ):ℂ)*z)

theorem lift15_kernel_real (q r s a b t w : ℝ) :
    lift15Kernel q r s a b t w = phase15Bias q w *
      ((gaussianPDFReal 0 1 (t-q*w)*gaussianPhi (t-q*w+(a+(q-r)*w))*
        gaussianPhi (t-q*w+(b+(q-s)*w)):ℝ):ℂ) := by
  rw [lift15Kernel,phase15_density,show t-q*w+(a+(q-r)*w) = t+a-r*w by ring,
    show t-q*w+(b+(q-s)*w) = t+b-s*w by ring]
  simp only [phase15Shift,lift15Arg,←ofReal_mul,←ofReal_sub,
    gauss15_cdf_real,gauss15_density_real,mul_assoc]

theorem lift15_real (q r s a b w : ℝ) :
    lift15J q r s a b w = phase15Bias q w * lift15Pair q r s a b w := by
  unfold lift15J lift15Pair
  simp only [lift15_kernel_real,←ofReal_mul,←ofReal_add,gauss15_p_real,
    ←tri8_mass_eval,tri8Mass]
  rw [integral_mul_left,integral_complex_ofReal]
  exact congrArg (fun v : ℝ => phase15Bias q w * v) (integral_sub_right_eq_self
    (fun t => gaussianPDFReal 0 1 t*gaussianPhi (t+(a+(q-r)*w))*gaussianPhi (t+(b+(q-s)*w)))
    (q*w))

theorem lift15_pair_diff (q r s a b : ℝ) :
    Differentiable ℂ (lift15Pair q r s a b) := fun z =>
  (gauss15_p_deriv (shift15_affine a (q-r)) (shift15_affine b (q-s)) z).differentiableAt

theorem lift15_ext {F G : ℂ → ℂ} (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (he : ∀ w : ℝ, F w = G w) : F = G := by
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [ofReal_zero] using
        ((continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ h => ofReal_ne_zero.mpr h)
  have h1 : AnalyticOnNhd ℂ F univ := fun z _ => hf.analyticAt z
  have h2 : AnalyticOnNhd ℂ G univ := fun z _ => hg.analyticAt z
  exact AnalyticOnNhd.eq_of_frequently_eq h1 h2
    (ht.frequently (Eventually.of_forall he).frequently)

theorem lift15_identity (q r s a b : ℝ) (z : ℂ) :
    lift15J q r s a b z = phase15Bias q z * lift15Pair q r s a b z := by
  have hv : Differentiable ℂ (phase15Bias q) := by unfold phase15Bias phase15Shift; fun_prop
  exact congrFun (lift15_ext (lift15_entire q r s a b) (hv.mul (lift15_pair_diff q r s a b))
    (lift15_real q r s a b)) z

end Selection