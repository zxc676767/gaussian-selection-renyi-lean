import Run18OrderHitSquare

/-! A point of the projected region yields a genuine direct transition at one admissible order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

theorem orderhit18_forward (ha : 0 < a) (hp : (orderhit18Region n E a c).Nonempty) :
    ∃ b ∈ Icc a c, OrderHit18Transition n E b := by
  obtain ⟨⟨x,y⟩,hxy⟩ := hp
  obtain ⟨hx,hxy,hy,⟨i,j⟩,⟨he,hne,_⟩,u,_,b,hb,hw⟩ := orderhit18_mem.mp hxy
  obtain ⟨hu,hi,hj⟩ := orderhit18_identify (ha.trans_le hb.1) hx hy hxy hw
  have hh : u ∈ Ioo 0 (log n) := ⟨hx.trans hu.1,hu.2.trans hy⟩
  refine ⟨b,hb,u,⟨hh,?_⟩,?_⟩
  · exact fun e => hne (hi.trans (e.trans hj.symm))
  rw [← hi,← hj]
  exact he

omit [NeZero n] in
theorem orderhit18_mono (ha : a ≤ b) :
    orderhit18Region n E b c ⊆ orderhit18Region n E a c := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hxy,hy,ij,hij,u,hu,t,ht,hw⟩ := orderhit18_mem.mp h
  exact orderhit18_mem.mpr ⟨hx,hxy,hy,ij,hij,u,hu,t,⟨ha.trans ht.1,ht.2⟩,hw⟩

omit [NeZero n] in
theorem orderhit18_subset : orderhit18Region n E a c ⊆ Ioo 0 (log n) ×ˢ Ioo 0 (log n) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hxy,hy,_⟩ := orderhit18_mem.mp h
  exact ⟨⟨hx,hxy.trans hy⟩,hx.trans hxy,hy⟩

end Selection
