import Run18RootMassCell

/-! Cutting an interval at any zero preserves the reciprocal lengths strictly to either side of the cut. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F : ℝ → ℝ} {a b c x y : ℝ}

theorem rootmass18_left (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hz : c ∈ Ioo a b) (he : F c = 0) (hx : x ∈ Ioo a c) :
    rootmass18Density F a b x = rootmass18Density F a c x := by
  apply congrArg Inv.inv
  apply orbit11_length_congr
  intro y hy
  constructor
  · rintro ⟨hy',hne,hg⟩
    have hx' := orbit11_interior ha (hz.2.le.trans hb) hx
    refine ⟨⟨hy'.1,?_⟩,hne,hg⟩
    rcases lt_trichotomy y c with h|h|h
    · exact h
    · exact (hne (h.symm ▸ he)).elim
    exact (rootmass18_clear hc hx' hy hg he hx.2 h).elim
  rintro ⟨hy',hne,hg⟩
  exact ⟨⟨hy'.1,hy'.2.trans hz.2⟩,hne,hg⟩

theorem rootmass18_right (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hz : c ∈ Ioo a b) (he : F c = 0) (hx : x ∈ Ioo c b) :
    rootmass18Density F a b x = rootmass18Density F c b x := by
  apply congrArg Inv.inv
  apply orbit11_length_congr
  intro y hy
  constructor
  · rintro ⟨hy',hne,hg⟩
    have hx' := orbit11_interior (ha.trans hz.1.le) hb hx
    refine ⟨⟨?_,hy'.2⟩,hne,hg⟩
    rcases lt_trichotomy c y with h|h|h
    · exact h
    · exact (hne (h ▸ he)).elim
    rw [min_comm,max_comm] at hg
    exact (rootmass18_clear hc hy hx' hg he h hx.1).elim
  rintro ⟨hy',hne,hg⟩
  exact ⟨⟨hz.1.trans hy'.1,hy'.2⟩,hne,hg⟩

end Selection
