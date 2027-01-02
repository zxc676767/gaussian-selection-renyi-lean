import Run18RateWidthScale
import Run18TailWidthFixed

/-! After centering, the difference between the true Gaussian width and the sum of one-coordinate costs is negligible even at the finer scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem ratewidth18_deviation (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => (tailwidth18Z (P i) (b i) (f i) -
      ∑ k, tailcost18U (b i) (tailwidth18Y (P i) (J i) (b i) k)) / ratescale18R (b i))
      F (𝓝 0) := by
  apply ratewidth18_scale hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hv,tailwidth18_cut hb n,
    tailwidth18_deviation hp hb hm (by norm_num : (1:ℝ)/12 < 1/6) 1 he] with i hi hh ht
  rw [Real.dist_eq,sub_zero]
  simpa only [pow_one] using ht n (P i) (J i) hh hi.1 hi.2.1 hi.2.2

end Selection
