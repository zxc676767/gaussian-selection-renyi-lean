import Run18RateFixSlope
import Run18RateFixCenter

/-! Curvature at a moving argument in the full logarithmic window, normalized with the fixed center rather than the moving argument. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratefix18_ratio (hb : Tendsto b F (𝓝[>] 0))
    (ht : RateFix18 F b (fun i => b i*g i) horizon18Z) :
    RateFix18 F b (fun i => g i / centerlaw18K (b i)) 1 := by
  have h := ht.div (ratefix18_center hb) centerlaw18_z.ne'
  rw [div_self centerlaw18_z.ne'] at h
  apply h.congr
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2] with i hi
  exact mul_div_mul_left _ _ (ne_of_gt hi)

theorem ratefix18_curve (hb : Tendsto b F (𝓝[>] 0))
    (ht : RateFix18 F b (fun i => b i*g i) horizon18Z) :
    RateFix18 F b (fun i => (√(centerlaw18K (b i)))^3 * quant18Curve (g i)) (-1/2) := by
  have hh := (ratefix18_ratio hb ht).sqrt zero_lt_one
  rw [sqrt_one] at hh
  have h := (ratefix18_natural hb centerlaw18_z ht.1).div (hh.pow 3) (by positivity)
  rw [one_pow,div_one] at h
  apply h.congr
  filter_upwards [(horizon18_escape centerlaw18_z hb ht.1).eventually
    (eventually_gt_atTop 0)] with i hi
  have he : 0 < √(g i) := sqrt_pos.mpr hi
  rw [sqrt_div hi.le,div_pow,div_div_eq_mul_div]
  rw [mul_assoc,mul_div_cancel_left₀ _ (pow_pos he 3).ne',mul_comm]

end Selection
