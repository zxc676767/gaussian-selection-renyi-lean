import Run18GiniPlan

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {x v : ℝ}

theorem Gini18Plan.identify [l.NeBot] (s : Gini18Plan l b h p v)
    (hx : Tendsto (fun i => floor18S (p i) (b i)) l (𝓝 x)) : x = v := by
  obtain ⟨hz,w,hw,he⟩ := s.trial
  have hf := s.opt.mono fun _ hi => gini18_fit hi.1 hi.2
  have hp := gini18_positive s.order s.depth hx hw hf he
  have hy := gini18_data s.order s.depth hx hp hf
  apply gini18_unique hp s.pos hz _ (le_of_tendsto_of_tendsto hy hw he)
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := floor18Z)).min hx) s.cap
  exact s.box.mono fun _ hi => min_le_min le_rfl hi.2

theorem Gini18Plan.support (s : Gini18Plan l b h p v) :
    Tendsto (fun i => floor18U (positiveSupport (p i)).card (b i)) l (𝓝 v) := by
  have hx : Tendsto (fun i => floor18S (p i) (b i)) l (𝓝 v) := by
    apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s.box.mono fun _ hi => hi.1)
    intro x _ hc
    obtain ⟨f,hf,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
    exact (s.refineFilter hf).identify ht
  have he := hx.add (floor18_mesh_limit (show Tendsto b l (𝓝 0) from rare18_zero.comp s.order))
  rw [add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hx he
  · exact s.opt.mono fun _ hi => (floor18_mesh (gini18_support hi.1 hi.2).1 hi.1.order.1).2
  exact s.opt.mono fun _ hi => sub_le_iff_le_add.mp
    (floor18_mesh (gini18_support hi.1 hi.2).1 hi.1.order.1).1

end Selection
