import Run18CenterLawScale

/-! Convert the dimension scale to the exponent used in the manuscript, with strict slack before the limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thinband18_exponent (ht : t < horizon18Z) :
    ∃ a < (1:ℝ)/2, ∀ᶠ u : ℝ in 𝓝[>] 0, t/(2*u) < a*centerlaw18K u := by
  have hp := centerlaw18_z
  have hs : t/(2*horizon18Z) < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨a,ha,hb⟩ := exists_between hs
  have he := (div_lt_iff₀ (by positivity : 0 < 2*horizon18Z)).mp ha
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hf := (centerlaw18_center hu).const_mul (2*a)
  refine ⟨a,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,hf.eventually (lt_mem_nhds
    (show t < 2*a*horizon18Z by linarith only [he]))] with u hv hx
  have hpos : 0 < u := hv
  rw [div_lt_iff₀ (by positivity : 0 < 2*u)]
  linarith only [hx]

theorem thinband18_mono (ht : 0 < t) (hx : 0 < x) (hxu : x ≤ u) :
    exp (t/(2*u)) ≤ exp (t/(2*x)) := by
  exact exp_le_exp.mpr (div_le_div_of_nonneg_left ht.le (by positivity) (by linarith))

end Selection
