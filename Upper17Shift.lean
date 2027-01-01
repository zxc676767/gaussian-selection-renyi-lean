import Upper17Taylor
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
open Filter Metric Set BoundedContinuousFunction
open scoped Topology
namespace Selection

abbrev Upper17Space := ℝ →ᵇ ℂ

def upper17Shift (z : ℂ) : Upper17Space :=
  let f : C(ℝ,ℂ) := ⟨fun t => gauss15Φ (t+z),
    (continuous_iff_continuousAt.mpr fun x => (gauss15_cdf x).continuousAt).comp
      (Complex.continuous_ofReal.add continuous_const)⟩
  mkOfBound f (2*((1+scoreNormalConst*|z.im|)*Real.exp (z.im^2/2)))
    (dist_le_two_norm' (f := (f : ℝ → ℂ)) fun t => by
      simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using gauss15_cdf_bound (t+z))

def upper17Density (z : ℂ) : Upper17Space :=
  let f : C(ℝ,ℂ) := ⟨fun t => gauss15φ (t+z),
    (continuous_iff_continuousAt.mpr fun x => (gauss15_density x).continuousAt).comp
      (Complex.continuous_ofReal.add continuous_const)⟩
  mkOfBound f (2*(scoreNormalConst*Real.exp (z.im^2/2)))
    (dist_le_two_norm' (f := (f : ℝ → ℂ)) fun t => by
      simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using gauss15_density_bound (t+z))

theorem upper17_shift_apply (z : ℂ) (t : ℝ) : upper17Shift z t = gauss15Φ (t+z) := rfl

theorem upper17_shift_real (a t : ℝ) : upper17Shift a t = (gaussianPhi (t+a):ℂ) := by
  rw [upper17_shift_apply,←Complex.ofReal_add,gauss15_cdf_real]

theorem upper17_density_real (a t : ℝ) :
    upper17Density a t = (ProbabilityTheory.gaussianPDFReal 0 1 (t+a):ℂ) := by
  change gauss15φ (t+(a:ℂ)) = _
  rw [←Complex.ofReal_add,gauss15_density_real]

theorem upper17_shift_deriv (z : ℂ) : HasDerivAt upper17Shift (upper17Density z) z := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have hk := upper17_cap_pos z
  have h : ∀ᶠ w in 𝓝 z, ‖w-z‖ < min 1 (ε/upper17Cap z) := by
    simpa only [mem_ball,dist_eq_norm] using
      (show ∀ᶠ w in 𝓝 z, w ∈ ball z (min 1 (ε/upper17Cap z)) from
        ball_mem_nhds z (lt_min zero_lt_one (div_pos he hk)))
  filter_upwards [h] with w hw
  obtain ⟨hw,hw'⟩ := lt_min_iff.mp hw
  apply (BoundedContinuousFunction.norm_le (mul_nonneg he.le (norm_nonneg _))).mpr
  intro t
  exact (upper17_taylor t hw.le).trans (mul_le_mul_of_nonneg_right
    ((mul_comm _ _).trans_le ((lt_div_iff₀ hk).mp hw').le) (norm_nonneg _))

theorem upper17_shift_analytic (x : ℝ) :
    AnalyticAt ℝ (fun a : ℝ => upper17Shift a) x := by
  have hd : Differentiable ℂ upper17Shift := fun z => (upper17_shift_deriv z).differentiableAt
  have hc : AnalyticAt ℝ upper17Shift (Complex.ofRealCLM x) :=
    (hd.analyticAt _).restrictScalars
  exact hc.comp (Complex.ofRealCLM.analyticAt _)

end Selection