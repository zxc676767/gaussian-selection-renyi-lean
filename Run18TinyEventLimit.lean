import Run18RateWindowResult

/-! The common transition stays in the compact interval between its limiting mass and the following one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinyevent18_limit (r : ℕ) :
    Tendsto (fun u => centerlaw18M u (rateuniversal18H r u)) (𝓝[>] 0)
      (𝓝 (rung18Next (r+1))) := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hv := ((rateevent18_limit (r+2) (rateuniversal18Index r)).mul
    (ratescale18_zero hb)).add_const (rung18Next (r+1))
  rw [mul_zero,zero_add] at hv
  apply hv.congr'
  filter_upwards [ratescale18_pos hb] with u hu
  change (centerlaw18M u (rateuniversal18H r u) - rung18Next (r+1)) /
    ratescale18R u * ratescale18R u + rung18Next (r+1) = _
  rw [div_mul_cancel₀ _ hu.ne',sub_add_cancel]

end Selection
