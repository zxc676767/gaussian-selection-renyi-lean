import Run18RootPathResult
import Run18RootConstSeries

/-! On the open interval, the derivative vanishes at every angle and hence the width is constant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootconst18_middle [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hi : rootrows18Many k l m α h) {v : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    gaussianWidth (B.ray u (orbit11Radius k l m α h u)) =
    gaussianWidth (B.ray v (orbit11Radius k l m α h v)) := by
  let f := fun t => gaussianWidth (B.ray t (orbit11Radius k l m α h t))
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f 0 t :=
    fun t ht => rootpath18_result B ha hl ((rootconst18_series ha hk hl hm hi).1 t ht)
  have hf : DifferentiableOn ℝ f (Ioo 0 1) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  change f u = f v
  refine (convex_Ioo (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (f := f) (𝕜 := ℝ) hf ?_ hu hv
  intro t ht
  rw [fderivWithin_of_isOpen isOpen_Ioo ht]
  ext
  simp [← deriv_fderiv,(hd t ht).deriv]

end Selection
