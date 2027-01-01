import Upper17Bins

noncomputable section
open Set Real
namespace Selection
variable {n k l d j : ℕ} [NeZero n] {α h u : ℝ}

theorem upper17_pick_ok (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (hj : j < d)
    (ho : Upper17Occupied n k l α h d j) :
    let v := upper17Pick n k l α h d j
    v ∈ Ico (upper17L d j) (upper17R d j) ∧ v ∈ Ioo (0:ℝ) 1 ∧
      orbit11Track k l (n-(k+l)) α h v = fill15Upper n α h := by
  obtain ⟨hl,he,hu⟩ := upper17_bin_bounds hj
  have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
  dsimp only
  unfold upper17Pick
  split
  · rename_i h'
    exact ⟨⟨le_rfl,he⟩,⟨h'.1,he.trans_le hu⟩,h'.2⟩
  rename_i h'
  obtain ⟨hv,hw⟩ := S.extract ha hl hu (ho.resolve_left h')
  exact ⟨⟨hv.1.le,hv.2⟩,orbit11_interior hl hu hv,hw.trans (fill15_upper_value ha hh).symm⟩

theorem upper17_pick_exists (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : orbit11Track k l (n-(k+l)) α h u = fill15Upper n α h) (hd : 0 < d) :
    ∃ j < d, Upper17Occupied n k l α h d j ∧
      dist (upper17Pick n k l α h d j) u < 1/(d:ℝ) := by
  obtain ⟨j,hj,hI⟩ := upper17_bin_cover hd hu
  obtain ⟨hl,_,hb⟩ := upper17_bin_bounds hj
  have ho : Upper17Occupied n k l α h d j := by
    rcases hI.1.eq_or_lt with rfl|hu'
    · exact Or.inl ⟨hu.1,he⟩
    have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
    exact Or.inr ((S.has_winner ha hl hb).mpr
      ⟨u,⟨hu',hI.2⟩,he.trans (fill15_upper_value ha hh)⟩)
  exact ⟨j,hj,ho,upper17_bin_dist (upper17_pick_ok ha hh hr hj ho).1 hI⟩

end Selection
