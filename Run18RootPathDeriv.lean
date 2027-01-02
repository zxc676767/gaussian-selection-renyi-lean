import Full10Stationary

/-! Transfer the zero variation at a priced solution to any local coordinate on the same face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem PriceSolution.rootpath18_deriv [NeZero n] {v : Fin n → ℝ} {f : ℝ → Fin n → ℝ}
    (hs : PriceSolution α h (f u) v) (ha : 1 < α)
    (he : ∀ᶠ t in 𝓝 u, f t ∈ full10Face α h (f u))
    (hd : ∀ i, DifferentiableAt ℝ (fun t => f t i) u) :
    HasDerivAt (fun t => gaussianWidth (f t)) 0 u := by
  let g := fun t : ℝ => f (t+u)
  have hshift : Tendsto (fun t : ℝ => t+u) (𝓝 0) (𝓝 u) := by
    simpa only [zero_add] using
      ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).add_const u)
  have hp : Full10Path α h (f u) g (fun i => deriv (fun t => f t i) u) := by
    refine ⟨by simp [g],hshift.eventually he,?_⟩
    intro i
    simpa [Function.comp_def,g] using (hd i).hasDerivAt.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).add_const u) (zero_add u).symm
  have hw := hs.full10_stationary ha hp
  simpa [Function.comp_def,g] using hw.comp_of_eq u
    ((hasDerivAt_id' u).sub_const u) (sub_self u).symm

end Selection
