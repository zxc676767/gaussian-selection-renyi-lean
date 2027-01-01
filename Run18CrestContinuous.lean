import Run18CrestProfile

/-! No implicit differentiation at the two boundary roots. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem crest18_joint_limit {ι : Type*} {l : Filter ι} {d u : ι → ℝ} {x y : ℝ}
    (hd : Tendsto d l (𝓝 x)) (hu : Tendsto u l (𝓝 y)) :
    Tendsto (fun i => crest18I (d i) (u i)) l (𝓝 (crest18I x y)) := by
  have hc : Continuous (fun z : ℝ × ℝ => crest18I z.1 z.2) := by
    unfold crest18I
    fun_prop
  have he := (hc.tendsto (x,y)).comp (hd.prod_mk_nhds hu)
  exact he

theorem crest18_cont : ContinuousOn crest18U (Ici (0:ℝ)) := by
  intro d hd
  apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
  intro f hf
  have ht : Tendsto (fun x : ℝ => x) f (𝓝 d) := tendsto_id.mono_left
    (hf.trans nhdsWithin_le_nhds)
  have h : ∀ᶠ x : ℝ in f, x ≤ floor18Z/2 ∨ floor18Z/2 ≤ x :=
    Eventually.of_forall fun x => le_total _ _
  rcases Ultrafilter.eventually_or.mp h with h|h
  · have hu : ∀ᶠ x : ℝ in f, 0 ≤ x := hf self_mem_nhdsWithin
    have hr := (hu.and h).mono fun x hx => crest18_root (d := x) hx
    have he : Icc (floor18Z/2) dagger18Z ∈ Ultrafilter.map crest18U f :=
      hr.mono fun _ hx => hx.bounds
    obtain ⟨u,hk,hh⟩ := (isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc) _ he
    have hx : Tendsto crest18U f (𝓝 u) := hh
    have hg := crest18_joint_limit ht hx
    have hz : crest18I d u = 0 := tendsto_nhds_unique hg
      (tendsto_const_nhds.congr' (hr.mono fun _ h' => h'.zero.symm))
    have hw := crest18_root (show d ∈ Icc (0:ℝ) (floor18Z/2) from ⟨hd,le_of_tendsto ht h⟩)
    rw [hw.unique ⟨hw.domain,hk,hz⟩]
    exact hx
  rw [crest18_end (ge_of_tendsto ht h)]
  exact ((ht.const_sub floor18Z).max (tendsto_const_nhds (x := (0:ℝ)))).congr'
    (h.mono fun _ hx => (crest18_end hx).symm)

end Selection
