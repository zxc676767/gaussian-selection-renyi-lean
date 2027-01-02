import Run18RateQuantResult

/-! The exponentially weighted Gaussian quantile derivative is eventually increasing to the right of the center, uniformly over the entire half-line. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def tinyslope18H (u x : ℝ) := quant18Slope x * exp (u*x)

theorem tinyslope18_d (u : ℝ) (hx : 0 < x) :
    HasDerivAt (tinyslope18H u) ((quant18Curve x + u * quant18Slope x) * exp (u*x)) x := by
  convert (quant18_slope_d hx).mul ((hasDerivAt_id' x).const_mul u).exp using 1
  ring

theorem tinyslope18_sign :
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, 1 ≤ u*x → 0 < quant18Curve x + u * quant18Slope x := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    quant18_slope_limit.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)),
    quant18_curve_limit.eventually (lt_mem_nhds (show -(3:ℝ)/4 < -1/2 by norm_num))]
    with x hx ha hc
  intro u hu
  have ht := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ √x * quant18Slope x from le_trans (by norm_num : (0:ℝ) ≤ 3/4) ha.le)
  have he : (√x)^3 * (quant18Curve x + u * quant18Slope x) =
      (√x)^3 * quant18Curve x + u*x * (√x * quant18Slope x) := by
    rw [pow_succ (√x) 2,sq_sqrt hx.le]
    ring
  have hb : 0 < (√x)^3 * (quant18Curve x + u * quant18Slope x) := by
    rw [he]
    linarith
  exact pos_of_mul_pos_right hb (by positivity)

end Selection
