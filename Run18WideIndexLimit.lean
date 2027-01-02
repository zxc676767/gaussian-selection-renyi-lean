import Run18WideIndexBase
import Run18CenterLawScale

/-! Below saturation the logarithmic dimension has a definite finite scaled limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideindex18_limit (hb : Tendsto b F (𝓝[>] 0))
    (hn : ∀ᶠ i in F, 0 < N i)
    (hw : Tendsto (fun i => wideindex18W (N i) (centerlaw18K (b i))) F (𝓝 x))
    (hx : x < 11/10) :
    Tendsto (fun i => b i*log (N i)) F (𝓝 (horizon18Z*x^2)) := by
  refine ((centerlaw18_center hb).mul (hw.pow 2)).congr' ?_
  filter_upwards [hn,hw.eventually (gt_mem_nhds hx),
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hl hk
  have hp : 0 ≤ log (N i) := log_nonneg (by exact_mod_cast hi)
  have hv : √(log (N i)/centerlaw18K (b i)) < 11/10 :=
    lt_of_not_ge fun h => (not_lt_of_ge (le_min h le_rfl)) hl
  change b i * centerlaw18K (b i) * wideindex18W (N i) (centerlaw18K (b i)) ^ 2 = _
  rw [wideindex18W,min_eq_left hv.le,sq_sqrt (div_nonneg hp hk.le),mul_assoc,
    mul_div_cancel₀ _ hk.ne']

end Selection
