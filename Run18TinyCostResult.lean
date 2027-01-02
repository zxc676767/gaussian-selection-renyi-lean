import Run18TinyCostMean
import Run18TinySlopeResult
import Run18TailUniformResult

/-! For every prescribed real slope, all small enough normalized follower masses have cost at least that slope times mass, uniformly for small order excess. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinycost18_result (hb : Tendsto b F (𝓝[>] 0)) (a : ℝ) :
    ∃ δ > (0:ℝ), ∀ᶠ i in F, ∀ y ∈ Icc (0:ℝ) δ, a*y ≤ tailcost18U (b i) y := by
  let t := √((|a|+1)/tailtay18C)
  have ht : 0 ≤ t := sqrt_nonneg _
  have hc := tailunif18_pos
  have he : a < t^2*tailtay18C := by
    rw [show t^2 = (|a|+1)/tailtay18C from sq_sqrt (by positivity),div_mul_cancel₀ _ hc.ne']
    exact (le_abs_self _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hs : Tendsto (fun i => tailtay18T (b i) t) F (𝓝 (t^2*tailtay18C)) :=
    tailtay18_limit hb tendsto_const_nhds
  refine ⟨exp (-t),exp_pos _,?_⟩
  filter_upwards [tinyslope18_result hb,(centerlaw18_escape hb).eventually
    (eventually_gt_atTop 0),(tendsto_nhdsWithin_iff.mp hb).2,hs.eventually (lt_mem_nhds he)]
    with i hi hk hu hh
  intro y hy
  exact (mul_le_mul_of_nonneg_right (le_of_lt hh) hy.1).trans
    (tinycost18_linear hu ht hk hi.2 hy)

end Selection
