import Run18RaceLeast

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {D U v T : ℝ} {S : Set ℝ}

theorem Race18Plan.cluster (s : Race18Plan l b h p D S)
    (hc : MapClusterPt U l (fun i => floor18S (p i) (b i))) :
    U ∈ S ∧ IsLeast (race18G D '' S) (race18G D U) := by
  obtain ⟨f,hf,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have h := s.refineFilter hf
  have hh : 0 ≤ U := ge_of_tendsto ht (h.box.mono fun _ hi => hi.1.1)
  obtain ⟨hm,he,_⟩ := h.solution hh ht
  exact ⟨hm,he⟩

theorem Race18Plan.attained [l.NeBot] (s : Race18Plan l b h p D S) :
    ∃ x ∈ S, IsLeast (race18G D '' S) (race18G D x) := by
  have he : ∀ᶠ i in l, floor18S (p i) (b i) ∈ Icc (0:ℝ) 4 := s.box.mono fun _ hi => hi.1
  obtain ⟨x,_,hc⟩ := isCompact_Icc.exists_mapClusterPt
    (u := fun i => floor18S (p i) (b i)) (f := l) (le_principal_iff.mpr (mem_map.mpr he))
  exact ⟨x,s.cluster hc⟩

theorem Race18Plan.support (s : Race18Plan l b h p D S)
    (hu : ∀ x ∈ S, IsLeast (race18G D '' S) (race18G D x) → x = U) :
    Tendsto (fun i => 2*b i*log (positiveSupport (p i)).card) l (𝓝 U) := by
  have hx : Tendsto (fun i => floor18S (p i) (b i)) l (𝓝 U) := by
    apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s.box.mono fun _ hi => hi.1)
    intro x _ hc
    exact hu x (s.cluster hc).1 (s.cluster hc).2
  have he := hx.add (floor18_mesh_limit (show Tendsto b l (𝓝 0) from rare18_zero.comp s.order))
  rw [add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hx he
  · exact s.opt.mono fun _ hi => (floor18_mesh (rare18_support hi.1 hi.2).1 hi.1.order.1).2
  exact s.opt.mono fun _ hi => sub_le_iff_le_add.mp
    (floor18_mesh (rare18_support hi.1 hi.2).1 hi.1.order.1).1

end Selection
