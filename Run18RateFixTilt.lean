import Run18RateFixCurve
import Run18RateQuantResult

/-! The rescaled entropy term can be recovered from the slope at the center and a small exponential tilt. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratefix18_scaled (hk : 0 < centerlaw18K u) (t : ℝ) :
    (√(centerlaw18K u))^3 * (u^2 * centererr18R u * exp (-(u*t))) =
      (u*centerlaw18K u * (√(centerlaw18K u) * quant18Slope (centerlaw18K u)) -
        u*tailtay18A u) * exp (u*centerlaw18K u - u*t) := by
  have he : exp (-(u*t)) = exp (-(u*centerlaw18K u)) *
      exp (u*centerlaw18K u-u*t) := by
    rw [←exp_add]
    congr 1
    ring
  rw [he,tailtay18A,centererr18V,pow_succ _ 2,sq_sqrt hk.le]
  ring

theorem ratefix18_linear (hb : Tendsto b F (𝓝[>] 0)) :
    RateFix18 F b (fun i => b i * tailtay18A (b i)) 0 := by
  have ht : Tendsto (fun i => tailtay18A (b i)) F (𝓝 0) := centererr18_slope hb
  have hl := (tendsto_nhdsWithin_iff.mp hb).1.mul ht
  have hh := (ratescale18_div hb).mul ht
  rw [mul_zero] at hl hh
  refine ⟨hl,hh.congr' ?_⟩
  filter_upwards with i
  rw [sub_zero,div_mul_eq_mul_div]

theorem ratefix18_tilt (hb : Tendsto b F (𝓝[>] 0))
    (ht : RateFix18 F b (fun i => b i*g i) horizon18Z) :
    RateFix18 F b (fun i => (√(centerlaw18K (b i)))^3 *
      ((b i)^2 * centererr18R (b i) * exp (-(b i*g i)))) horizon18Z := by
  have hc := ratefix18_center hb
  have hs := ratefix18_slope hb centerlaw18_z (centerlaw18_center hb)
  have he := ((hc.mul hs).sub (ratefix18_linear hb)).mul (hc.sub ht).exp
  rw [mul_one,sub_zero,sub_self,Real.exp_zero,mul_one] at he
  apply he.congr
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  exact (ratefix18_scaled hi _).symm

end Selection
