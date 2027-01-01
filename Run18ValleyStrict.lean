import Run18ValleyArea

/-! A strict inversion contains a nonempty open rectangle after
moving both arguments into the interior of their width ranges. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {x y W t : ℝ} {f : ℝ → ℝ}

theorem valley18_strict (hf : ContinuousOn f (Icc 0 W))
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ W) (ht : f y < t) (hh : f y < f x) :
    0 < valley18Area f W t := by
  obtain ⟨m,hxm,hmy⟩ := exists_between hxy
  obtain ⟨b,hyb,hb⟩ := exists_between (lt_min ht hh)
  obtain ⟨hp,hq⟩ := valley18_open (hx.trans_lt hxm)
    (hf.mono (Icc_subset_Icc_right (hmy.le.trans hy)))
    ⟨x,⟨hx,hxm.le⟩,(lt_min_iff.mp hb).2⟩
  obtain ⟨hr,hs⟩ := valley18_open (hmy.trans_le hy)
    (hf.neg.mono (Icc_subset_Icc_left (hx.trans hxm.le)))
    (t := -b) ⟨y,⟨hmy.le,hy⟩,neg_lt_neg hyb⟩
  apply valley18_area.mpr
  apply lt_of_lt_of_le ((hp.prod hr).measure_pos volume (hq.prod hs))
  apply measure_mono
  rintro ⟨u,v⟩ ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩
  have hl : f v < b := neg_lt_neg_iff.mp hv'
  exact ⟨hu.1.le,hu.2.trans hv.1,hv.2.le,hl.trans (lt_min_iff.mp hb).1,
    (hl.trans hu').le⟩

theorem valley18_flat (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ W) (ht : f y < t)
    (he : ∀ z ∈ Ioo x y, f z = f y) : 0 < valley18Area f W t := by
  obtain ⟨m,hxm,hmy⟩ := exists_between hxy
  apply valley18_area.mpr
  have hl := (isOpen_Ioo.prod isOpen_Ioo).measure_pos
    (volume : Measure (ℝ × ℝ)) ((nonempty_Ioo.mpr hxm).prod (nonempty_Ioo.mpr hmy))
  apply hl.trans_le
  apply measure_mono
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  have hu' := he u ⟨hu.1,hu.2.trans hmy⟩
  have hv' := he v ⟨hxm.trans hv.1,hv.2⟩
  exact ⟨hx.trans hu.1.le,hu.2.trans hv.1,hv.2.le.trans hy,
    hv'.trans_lt ht,(hv'.trans hu'.symm).le⟩

end Selection
