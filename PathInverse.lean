import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! A differentiable inverse on a neighbourhood, with continuity of
the inverse derivative required only at the base point. -/
noncomputable section
open Filter
open scoped Topology
namespace Selection

theorem path_inverse {f d : ℝ → ℝ} {a : ℝ}
    (hd : ∀ᶠ s in 𝓝 a, HasDerivAt f (d s) s) (hc : ContinuousAt d a)
    (hn : d a ≠ 0) :
    ∃ g e : ℝ → ℝ, g (f a) = a ∧
      (∀ᶠ u in 𝓝 (f a), f (g u) = u ∧ HasDerivAt g (e u) u) ∧
      ContinuousAt e (f a) ∧ e (f a) = (d a)⁻¹ := by
  have hf := (hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd hc).hasStrictFDerivAt_equiv hn
  let L := hf.toPartialHomeomorph f
  have h0 : L.symm (f a) = a := hf.localInverse_apply_image
  have ht : Tendsto L.symm (𝓝 (f a)) (𝓝 a) := hf.localInverse_tendsto
  have hne : ∀ᶠ s in 𝓝 a, d s ≠ 0 := hc.eventually_ne hn
  refine ⟨L.symm,fun u => (d (L.symm u))⁻¹,h0,?_,?_,by dsimp only; rw [h0]⟩
  · have hu : f a ∈ L.target := hf.image_mem_toPartialHomeomorph_target
    filter_upwards [L.open_target.mem_nhds hu, ht.eventually hd, ht.eventually hne]
      with u hu' hd' hn'
    exact ⟨L.right_inv hu', L.hasDerivAt_symm hu' hn' hd'⟩
  show Tendsto (fun u => (d (L.symm u))⁻¹) (𝓝 (f a)) (𝓝 (d (L.symm (f a)))⁻¹)
  rw [h0]
  exact (hc.tendsto.comp ht).inv₀ hn

end Selection

