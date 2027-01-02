import Run18TailWidthCompare
import Run18TailWidthAverage

/-! A strict limiting comparison transfers to the original pair
of constrained Gaussian widths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem tailwidth18_strict (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (hw : ∀ᶠ i in F, Law (Q i) ∧ entropy (1+b i) (Q i) = f i ∧
      ∀ k, Q i k ≤ Q i (L i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v))
    (hz : Tendsto (fun i => tailwidth18Y (Q i) (L i) (b i)) F (𝓝 w))
    (he : shiftpair18Cost v < shiftpair18Cost w) :
    ∀ᶠ i in F, gaussianWidth (P i) < gaussianWidth (Q i) := by
  have ht := tailwidth18_gap hp hb hm hv hw hy hz
  have hh := mul_neg_of_pos_of_neg tailunif18_pos (sub_neg.mpr he)
  filter_upwards [ht.eventually (gt_mem_nhds hh)] with i hi
  apply lt_of_not_ge
  intro hl
  exact (not_lt.mpr (mul_nonneg (pow_nonneg (sqrt_nonneg _) _)
    (div_nonneg (sub_nonneg.mpr hl) (centerlaw18_radius _).le))) hi

end Selection
