import Run18RateScaleRatio

/-! An error negligible at the inverse-center scale is also negligible at the logarithmic displacement scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratewidth18_scale (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => centerlaw18K (b i)*g i) F (𝓝 0)) :
    Tendsto (fun i => g i / ratescale18R (b i)) F (𝓝 0) := by
  have h := (hg.mul (ratescale18_div hb)).div (centerlaw18_center hb) centerlaw18_z.ne'
  rw [zero_mul,zero_div] at h
  apply h.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0),ratescale18_pos hb] with i hi hk hr
  have hp : 0 < b i := hi
  simp only [Pi.div_apply]
  field_simp
  all_goals ring

end Selection
