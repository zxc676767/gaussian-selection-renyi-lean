import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace Selection

/-- Local domination on compact discs suffices for a holomorphic
integral. The derivative bound follows from Cauchy's estimate. -/
theorem lift15_param {F : ℝ → ℂ → ℂ} (hc : ∀ z, Continuous (fun t => F t z))
    (hd : ∀ t, Differentiable ℂ (F t))
    (hb : ∀ R : ℝ, ∃ g : ℝ → ℝ, Integrable g ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ t, ‖F t z‖ ≤ g t) :
    Differentiable ℂ (fun z => ∫ t, F t z) := by
  intro z
  let V := fun w t => deriv (F t) w
  obtain ⟨g,hi,hg⟩ := hb (‖z‖+2)
  have hm : StronglyMeasurable (V z) := by
    apply stronglyMeasurable_of_tendsto (𝓝[≠] z)
      (f := fun w t => slope (F t) z w)
    · intro w
      simp_rw [slope_def_field]
      exact ((hc w).sub (hc z) |>.div_const _).stronglyMeasurable
    exact tendsto_pi_nhds.mpr fun t => hasDerivAt_iff_tendsto_slope.mp ((hd t) z).hasDerivAt
  have hv (t : ℝ) (w : ℂ) (hw : w ∈ ball z 1) : ‖V w t‖ ≤ g t := by
    have hu : ∀ u ∈ sphere w 1, ‖F t u‖ ≤ g t := by
      intro u hu
      refine hg u ?_ t
      have he := dist_triangle u w z
      rw [mem_sphere] at hu
      rw [mem_ball] at hw
      linarith only [he,hu,hw,norm_sub_norm_le u z,dist_eq_norm u z]
    simpa only [V,div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      zero_lt_one (hd t).diffContOnCl hu
  have h0 : Integrable (fun t => F t z) :=
    hi.mono' (hc z).aestronglyMeasurable (ae_of_all _ (hg z (by linarith)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun w t => F t w) (F' := V) (bound := g) (x₀ := z) (ε := 1)
    zero_lt_one (Eventually.of_forall fun w => (hc w).aestronglyMeasurable)
    h0 hm.aestronglyMeasurable (ae_of_all _ hv) hi
    (ae_of_all _ fun t w _ => ((hd t) w).hasDerivAt)).2.differentiableAt

end Selection