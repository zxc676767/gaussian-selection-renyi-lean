import Run18RateScaleResult
import Run18QuantileLawResult

/-! An exact identity isolates the sole unbounded logarithm. After division by the transition scale the hazard ratio differs from one by a vanishing term. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratequant18D (u k : ℝ) := 2*(1-millsV (quant18Y k)) - (millsL (quant18Y k))^2 -
  log (quant18Ratio k) - log (4*π*(u*k))

theorem ratequant18_identity {k : ℝ} (hu : 0 < u) (hk : 0 < k) :
    (quant18H k)^2 - 2*k = ratequant18D u k - ratescale18L u := by
  have he : log (4*π*(u*k)) + ratescale18L u = log (2*π) + log (2*k) := by
    rw [ratescale18L,← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hl := quant18_log hk
  rw [ratequant18D,quant18_ratio_log hk]
  unfold millsV millsL quant18H
  unfold quant18H at hl
  linarith only [hl,he]

theorem ratequant18_ratio (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (ht : Tendsto (fun i => b i * g i) F (𝓝 m)) :
    Tendsto (fun i => (quant18Ratio (g i) - 1) / ratescale18R (b i)) F (𝓝 0) := by
  have hg := horizon18_escape hp hb ht
  have hl := (((((millsV_left_limit.comp (quant18_bot.comp hg)).const_sub 1).const_mul 2).sub
    ((millsL_left_limit.comp (quant18_bot.comp hg)).pow 2)).sub
    ((quant18_ratio.comp hg).log one_ne_zero)).sub
    ((ht.const_mul (4*π)).log (by positivity))
  have hv := (((ratescale18_div hb).mul hl).sub (ratescale18_log hb)).div
    (ht.const_mul 2) (by positivity)
  rw [zero_mul,sub_zero,zero_div] at hv
  apply hv.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    hg.eventually (eventually_gt_atTop 0),ratescale18_pos hb] with i hi hk hr
  have hu : 0 < b i := hi
  change (b i / ratescale18R (b i) * ratequant18D (b i) (g i) -
    b i * ratescale18L (b i) / ratescale18R (b i)) / (2*(b i*g i)) = _
  have he := ratequant18_identity hu hk
  rw [quant18Ratio]
  field_simp
  rw [he]
  ring

end Selection
