import Run18RateScaleResult
import Run18QuantileLawResult

/-! On any path k with u k tending to a positive constant, the squared inverse hazard and squared Mills correction are negligible at the logarithmic rate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratequant18_hazard (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (ht : Tendsto (fun i => b i * g i) F (𝓝 m)) :
    Tendsto (fun i => 1/((quant18H (g i))^2 * ratescale18R (b i))) F (𝓝 0) := by
  have hg := horizon18_escape hp hb ht
  have h := (ratescale18_div hb).div
    ((ht.const_mul 2).mul (quant18_ratio.comp hg)) (by positivity)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    hg.eventually (eventually_gt_atTop 0),ratescale18_pos hb] with i hi hk hr
  have hu : 0 < b i := hi
  have hv := quant18_positive (g i)
  simp only [Function.comp_apply,quant18Ratio]
  field_simp
  ring

theorem ratequant18_square (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (ht : Tendsto (fun i => b i * g i) F (𝓝 m)) :
    Tendsto (fun i => (millsL (quant18Y (g i)))^2 / ratescale18R (b i)) F (𝓝 0) := by
  have hg := horizon18_escape hp hb ht
  have hl := ((millsV_left_limit.comp (quant18_bot.comp hg)).const_sub 1).pow 2
  have h := hl.mul (ratequant18_hazard hb hp ht)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [ratescale18_pos hb] with i hr
  have hv := quant18_positive (g i)
  simp only [Function.comp_apply,millsV,sub_sub_cancel,← show
    quant18H (g i) = gaussianOmega (quant18Y (g i)) from rfl]
  field_simp
  ring

end Selection
