import Run18ThresholdBase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope

/-! Moving left secants of concave functions at a differentiability point.
Only convergence of values is required. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {g : ι → ℝ → ℝ}
  {d : ι → ℝ} {c : ℝ}

theorem facelimit18_lower (hf : HasDerivAt f c 0)
    (hg : ∀ r, Tendsto (fun i => g i r) l (𝓝 (f r)))
    (hc : ∀ᶠ i in l, ConcaveOn ℝ univ (g i) ∧ 0 < d i)
    {a : ℝ} (ha : a < c) :
    ∀ᶠ i in l, a < (g i 0 - g i (-d i))/d i := by
  have hr : Tendsto (fun r : ℝ => (f r - f 0)/r) (𝓝[>] 0) (𝓝 c) := by
    simpa only [zero_add,smul_eq_mul,div_eq_inv_mul] using hf.tendsto_slope_zero_right
  obtain ⟨r,h0,h1⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (hr.eventually (lt_mem_nhds ha))).exists
  have hr' := ((hg r).sub (hg 0)).div_const r
  filter_upwards [hc,hr'.eventually (lt_mem_nhds h1)] with i hi hi'
  have h := hi.1.slope_anti_adjacent (mem_univ _) (mem_univ _)
    (neg_lt_zero.mpr hi.2) (show 0 < r from h0)
  rw [sub_zero,zero_sub,neg_neg] at h
  exact lt_of_lt_of_le hi' h

end Selection
