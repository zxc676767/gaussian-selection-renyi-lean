import Run18RateQuantRatio
import Run18RateQuantSquare
import Run18RateScaleTransfer

/-! The Mills variance and the remaining logarithmic quantile error are both of smaller order than the displacement scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratequant18_variance (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (ht : Tendsto (fun i => b i * g i) F (𝓝 m)) :
    Tendsto (fun i => millsV (quant18Y (g i)) / ratescale18R (b i)) F (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ratequant18_square hb hp ht) ?_ ?_
  · filter_upwards [ratescale18_pos hb] with i hi
    exact div_nonneg (millsV_pos _).le hi.le
  filter_upwards [ratescale18_pos hb] with i hi
  exact div_le_div_of_nonneg_right (sub_pos.mp (millsQ_pos _)).le hi.le

theorem ratequant18_product (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (ht : Tendsto (fun i => b i * g i) F (𝓝 m)) :
    Tendsto (fun i => (quant18X (g i) * (quant18H (g i) / √2) -
      (2*g i - log (4*π*g i) + 1)) / ratescale18R (b i)) F (𝓝 0) := by
  have hg := horizon18_escape hp hb ht
  have hl := ratescale18_comp_zero (Real.differentiableAt_log (by norm_num : (1:ℝ) ≠ 0))
    (quant18_ratio.comp hg) (ratequant18_ratio hb hp ht)
  simp only [log_one,sub_zero,Function.comp_apply] at hl
  have h := (hl.neg.sub (ratequant18_variance hb hp ht)).sub (ratequant18_square hb hp ht)
  rw [neg_zero,sub_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with i hi
  rw [quant18_identity hi,sub_div,sub_div,neg_div]

end Selection
