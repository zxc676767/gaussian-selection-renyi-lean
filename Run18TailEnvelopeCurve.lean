import Run18TailTaylorBounded

/-! The absolute Gaussian curvature beyond the center is bounded
in the scale of the center, uniformly over the entire half-line. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}


theorem tailenv18_curve (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, ∀ t ≥ centerlaw18K (b i),
      |(√(centerlaw18K (b i)))^3 * quant18Curve t| ≤ 1 := by
  have he := quant18_curve_limit.abs.eventually
    (gt_mem_nhds (show |(-1:ℝ)/2| < 1 by rw [abs_lt]; constructor <;> norm_num))
  obtain ⟨r,hr⟩ := eventually_atTop.1 he
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_ge_atTop r)] with i hi
  intro t ht
  have hl : |(√t)^3 * quant18Curve t| ≤ 1 := le_of_lt (hr t (hi.trans ht))
  apply le_trans _ hl
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√(centerlaw18K (b i)))^3),
    abs_of_nonneg (by positivity : 0 ≤ (√t)^3)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt ht) 3) (abs_nonneg _)

theorem tailenv18_same (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18K (b i) / centerlaw18K (b i)) F (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  exact (div_self hi.ne').symm

end Selection
