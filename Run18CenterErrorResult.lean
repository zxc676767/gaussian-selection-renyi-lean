import Run18CenterErrorSlope
import Run18CenterErrorCurve
import Run18CenterErrorTilt

/-! Limit of the rescaled second derivative along any asymptotically
central argument. The order need not vary monotonically. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

variable {t : ι → ℝ}

theorem centererr18_tilt_limit (hb : Tendsto b F (𝓝[>] 0))
    (ht : Tendsto (fun i => t i/centerlaw18K (b i)) F (𝓝 1)) :
    Tendsto (fun i => (√(centerlaw18K (b i)))^3 *
      ((b i)^2 * centererr18R (b i) * exp (-(b i*t i)))) F (𝓝 horizon18Z) := by
  have hp := centerlaw18_z
  have h1 := (centerlaw18_center hb).sub (centererr18_product hb ht)
  rw [sub_self] at h1
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  rw [exp_zero] at h2
  have h3 := ((((centerlaw18_center hb).pow 2).mul
    (quant18_x_limit.comp (centerlaw18_escape hb))).div
    (centererr18_exp_limit hb) (by positivity)).mul h2
  rw [mul_one,show horizon18Z^2 * 2 / (2*horizon18Z) = horizon18Z by
    field_simp
    ring] at h3
  apply h3.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  exact (centererr18_tilt hi hk (t i)).symm

theorem centererr18_limit (hb : Tendsto b F (𝓝[>] 0))
    (ht : Tendsto (fun i => t i/centerlaw18K (b i)) F (𝓝 1)) :
    Tendsto (fun i => (√(centerlaw18K (b i)))^3 * centererr18W (b i) (t i))
      F (𝓝 (horizon18Z-1/2)) := by
  have h := (centererr18_curve hb ht).add (centererr18_tilt_limit hb ht)
  rw [show (-1:ℝ)/2+horizon18Z = horizon18Z-1/2 by ring] at h
  simpa only [centererr18W,mul_add] using h

end Selection
