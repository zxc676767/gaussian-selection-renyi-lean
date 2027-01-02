import Run18RateFixOperations
import Run18RateQuantProduct

/-! The normalized slope and variance of the inverse Gaussian tail approach their limits with error smaller than the logarithmic scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratefix18_slope (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (ht : Tendsto (fun i => b i*g i) F (𝓝 m)) :
    RateFix18 F b (fun i => √(g i) * quant18Slope (g i)) 1 := by
  have hr : RateFix18 F b (fun i => quant18Ratio (g i)) 1 :=
    ⟨quant18_ratio.comp (horizon18_escape hp hb ht),ratequant18_ratio hb hp ht⟩
  have hs := hr.sqrt zero_lt_one
  rw [sqrt_one] at hs
  have hx := hs.inv one_ne_zero
  rw [inv_one] at hx
  exact hx.congr (Eventually.of_forall fun i => quant18_hazard (g i))

theorem ratefix18_variance (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (ht : Tendsto (fun i => b i*g i) F (𝓝 m)) :
    RateFix18 F b (fun i => millsV (quant18Y (g i))) 0 := by
  refine ⟨millsV_left_limit.comp (quant18_bot.comp (horizon18_escape hp hb ht)),?_⟩
  simpa only [sub_zero] using ratequant18_variance hb hp ht

theorem ratefix18_natural (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (ht : Tendsto (fun i => b i*g i) F (𝓝 m)) :
    RateFix18 F b (fun i => (√(g i))^3 * quant18Curve (g i)) (-1/2) := by
  have h := ((RateFix18.const F b (-1/2)).mul ((ratefix18_slope hb hp ht).pow 3)).mul
    ((RateFix18.const F b 1).sub (ratefix18_variance hb hp ht))
  rw [one_pow,mul_one,sub_zero,mul_one] at h
  exact h.congr (Eventually.of_forall fun i => (quant18_curve_scale (g i)).symm)

end Selection
