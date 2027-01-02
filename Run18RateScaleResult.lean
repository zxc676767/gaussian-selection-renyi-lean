import Run18RateScaleRatio

/-! The linear shift is smaller than the chosen rate, while its square divided by the order increment is of exactly that rate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratescale18_q (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18Q (b i) / ratescale18R (b i)) F (𝓝 0) := by
  have ht := (ratescale18_shift hb).mul (ratescale18_log hb)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (ratescale18_top hb).eventually (eventually_gt_atTop 0)] with i hi hl
  have hp : 0 < b i := hi
  have hr : 0 < ratescale18R (b i) := mul_pos hp (pow_pos hl _)
  field_simp

theorem ratescale18_square (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (centerlaw18Q (b i))^2 / (b i * ratescale18R (b i))) F
      (𝓝 ((1/(2*horizon18Z-1))^2)) := by
  apply ((ratescale18_shift hb).pow 2).congr'
  filter_upwards with i
  rw [div_pow,mul_pow,ratescale18R,← mul_assoc,sq (b i)]

end Selection
