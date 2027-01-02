import Run18TailTaylorBounded

/-! Convert estimates for arbitrary choices to simultaneous estimates
on moving nonempty sets. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}


theorem tailenv18_select {α : Type*} {s : ι → Set α} {p : ι → α → Prop}
    (hs : ∀ i, (s i).Nonempty)
    (hp : ∀ f : ι → α, (∀ i, f i ∈ s i) → ∀ᶠ i in F, p i (f i)) :
    ∀ᶠ i in F, ∀ x ∈ s i, p i x := by
  classical
  have h : ∀ i, ∃ x ∈ s i, p i x → ∀ y ∈ s i, p i y := by
    intro i
    by_cases he : ∀ y ∈ s i, p i y
    · obtain ⟨x,hx⟩ := hs i
      exact ⟨x,hx,fun _ => he⟩
    simp only [not_forall,_root_.not_imp] at he
    obtain ⟨x,hx,hh⟩ := he
    exact ⟨x,hx,fun ht => (hh ht).elim⟩
  choose f hf hg using h
  exact (hp f hf).mono fun i => hg i

variable {r g : ι → ℝ}

theorem tailenv18_ratio (hb : Tendsto b F (𝓝[>] 0))
    (hr : Tendsto (fun i => r i/centerlaw18K (b i)) F (𝓝 0))
    (hg : ∀ i, g i ∈ Icc (centerlaw18K (b i)-r i) (centerlaw18K (b i))) :
    Tendsto (fun i => g i/centerlaw18K (b i)) F (𝓝 1) := by
  have hl := hr.const_sub 1
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
    have hh := div_le_div_of_nonneg_right (hg i).1 hi.le
    rwa [sub_div,div_self hi.ne'] at hh
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  exact (div_le_one hi).mpr (hg i).2

end Selection
