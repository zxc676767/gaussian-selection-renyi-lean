import Run18CenterLawScale
import Run18QuantileLawResult

/-! The Gaussian curvature on every path with asymptotically
unit relative displacement. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

variable {t : ι → ℝ}

theorem centererr18_product (hb : Tendsto b F (𝓝[>] 0))
    (ht : Tendsto (fun i => t i/centerlaw18K (b i)) F (𝓝 1)) :
    Tendsto (fun i => b i * t i) F (𝓝 horizon18Z) := by
  have h := (centerlaw18_center hb).mul ht
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  rw [mul_assoc,mul_div_cancel₀ _ hi.ne']

theorem centererr18_curve (hb : Tendsto b F (𝓝[>] 0))
    (ht : Tendsto (fun i => t i/centerlaw18K (b i)) F (𝓝 1)) :
    Tendsto (fun i => (√(centerlaw18K (b i)))^3 * quant18Curve (t i)) F (𝓝 (-1/2)) := by
  have hu := horizon18_escape centerlaw18_z hb (centererr18_product hb ht)
  have hh := ht.sqrt
  rw [sqrt_one] at hh
  have h := (quant18_curve_limit.comp hu).div (hh.pow 3) (by norm_num)
  rw [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
  have he : 0 < √(t i) := sqrt_pos.mpr hi
  change ((√(t i))^3 * quant18Curve (t i)) / (√(t i/centerlaw18K (b i)))^3 = _
  rw [sqrt_div hi.le,div_pow,div_div_eq_mul_div]
  rw [mul_assoc,mul_div_cancel_left₀ _ (pow_pos he 3).ne',mul_comm]

end Selection
