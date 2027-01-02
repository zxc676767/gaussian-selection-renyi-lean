import Run18CenterErrorNumerator
import Run18CenterErrorPrice

/-! Vanishing linear term at the shifted center. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

theorem centererr18_scaled (hu : 0 < u) (hk : 0 < centerlaw18K u) :
    (√(centerlaw18K u))^3 * centererr18V u (centerlaw18K u) =
      (√(centerlaw18K u) * quant18Slope (centerlaw18K u)) *
        (centerlaw18K u * centererr18N u) / (exp (u*centerlaw18K u)-1) := by
  rw [centererr18_pair hu hk,centererr18N,pow_succ _ 2,sq_sqrt hk.le]
  ring

theorem centererr18_slope (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (√(centerlaw18K (b i)))^3 *
      centererr18V (b i) (centerlaw18K (b i))) F (𝓝 0) := by
  have hp := centerlaw18_z
  have ht := ((quant18_slope_limit.comp (centerlaw18_escape hb)).mul
    (centererr18_numerator hb)).div (centererr18_exp_limit hb) (by positivity)
  rw [mul_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  exact (centererr18_scaled hi hk).symm

end Selection
