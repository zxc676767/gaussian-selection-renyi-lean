import Run18RateConeBase
import Run18TailWidthCompare

/-! The transformed finite-dimensional objective respects the order of the actual Gaussian widths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {q : Fin (n+1) → ℝ}

theorem ratecompare18_order (hp : 0 < m) (hm : 0 < centerlaw18M u h)
    (hw : gaussianWidth p ≤ gaussianWidth q) :
    ratecone18Z p u h m ≤ ratecone18Z q u h m := by
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp.le)
    (mul_pos tailunif18_pos hm).le
  apply sub_nonpos.mp
  rw [tailwidth18_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (centerlaw18_radius _).le)

end Selection
