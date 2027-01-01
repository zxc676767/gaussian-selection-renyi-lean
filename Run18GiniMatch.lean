import Run18GiniResult

/-! This includes the limiting cap zero and allows tied minimizers to vary. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {v : ℝ}

theorem gini18_match (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 0))
    (hc : Tendsto (fun i => min floor18Z (floor18U (n i) (b i))) l (𝓝 v))
    (hp : 0 ≤ v) :
    Tendsto (fun i => floor18U (positiveSupport (p i)).card (b i)) l (𝓝 v) ∧
    (0 < v → Tendsto (fun i => gaussianWidth (p i)/(h i*√(b i))) l (𝓝 (floor18F v))) := by
  refine ⟨?_,fun h => (gini18_plan ho hb hd ht hc h).value⟩
  rcases hp.eq_or_lt with h|h
  · subst v
    have hu : Tendsto (fun i => floor18U (n i) (b i)) l (𝓝 0) := by
      apply hc.congr'
      filter_upwards [(tendsto_order.mp hc).2 _ floor18_z_pos] with i hi
      exact min_eq_right (le_of_not_gt fun h => hi.ne (min_eq_left h.le))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu
    · filter_upwards [ho,hb.eventually self_mem_nhdsWithin] with i hi h0 using
        (apex18_basic h0 hi.2).1
    filter_upwards [ho,hb.eventually self_mem_nhdsWithin] with i hi h0 using
      (apex18_basic h0 hi.2).2
  exact (gini18_plan ho hb hd ht hc h).support

end Selection
