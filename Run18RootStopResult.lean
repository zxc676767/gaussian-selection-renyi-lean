import Run18RootStopNested
import Run18RootStopGrowth

/-! Two consecutive equal counts are equivalent to complete extraction at the earlier depth. This criterion also handles nonisolated zero sets, for which it never fires. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {a b x : ℝ} {j : ℕ}

theorem rootstop18_result (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1) :
    (orbit11Hits F j a b).card = (orbit11Hits F (j+1) a b).card ↔
    ∀ x, x ∈ orbit11Hits F j a b ↔ x ∈ Ioo a b ∧ F x = 0 := by
  have hs := rootstop18_nested F j a b
  constructor
  · intro he x
    refine ⟨orbit11_hits_sound hc ha hb,?_⟩
    rintro ⟨hx,hz⟩
    by_contra hn
    obtain ⟨y,hy,hm⟩ := rootstop18_growth hc ha hb hx hz hn
    rw [← Finset.eq_of_subset_of_card_le hs he.ge] at hy
    exact hm hy
  intro he
  apply congrArg Finset.card
  exact Finset.Subset.antisymm hs fun y hy => (he y).mpr (orbit11_hits_sound hc ha hb hy)

end Selection
