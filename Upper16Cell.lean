import Upper16Mesh

noncomputable section
open Real Set
namespace Selection

variable {n k l d j : ℕ} [NeZero n] {α h u : ℝ}

theorem upper16_depth_eq (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    upper16Depth n k l α h d j =
      orbit11Depth true n k l (n-(k+l)) α h (upper16Left d j) (upper16Right d j) := by
  unfold upper16Depth upper16Error orbit11Depth orbit11Error
  rw [fill15_upper_value ha hh]

theorem upper16_pick_eq (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    upper16Pick n k l α h d j =
      orbit11Angle true n k l (n-(k+l)) α h (upper16Left d j) (upper16Right d j) := by
  unfold upper16Pick orbit11Angle
  rw [upper16_depth_eq ha hh]
  unfold upper16Error orbit11Error
  simp only [fill15_upper_value ha hh]

theorem upper16_sound (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (ht : ((k,l),j) ∈ upper16Cells n α h d) :
    let v := upper16Pick n k l α h d j
    v ∈ Ioo (upper16Left d j) (upper16Right d j) ∧
    v ∈ Ioo (0:ℝ) 1 ∧ orbit11Track k l (n-(k+l)) α h v = fill15Upper n α h := by
  obtain ⟨hr,hj,hD⟩ := upper16_mem.mp ht
  obtain ⟨hL,hR⟩ := upper16_bounds hj
  have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
  rw [upper16_depth_eq ha hh] at hD
  rw [upper16_pick_eq ha hh,fill15_upper_value ha hh]
  obtain ⟨hv,he⟩ := S.extract ha hL hR hD
  exact ⟨hv,orbit11_interior hL hR hv,he⟩

/-- Every winning angle, including an isolated tie, is covered on
every positive mesh. The selected angle is itself an exact winner. -/
theorem upper16_complete (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : orbit11Track k l (n-(k+l)) α h u = fill15Upper n α h) (hd : 0 < d) :
    ∃ j, ((k,l),j) ∈ upper16Cells n α h d ∧
      dist (upper16Pick n k l α h d j) u < 2/(d:ℝ) := by
  obtain ⟨j,hj,hI⟩ := upper16_cover hd hu
  obtain ⟨hL,hR⟩ := upper16_bounds hj
  have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
  have ht : ((k,l),j) ∈ upper16Cells n α h d := by
    refine upper16_mem.mpr ⟨hr,hj,?_⟩
    rw [upper16_depth_eq ha hh,S.has_winner ha hL hR]
    exact ⟨u,hI,he.trans (fill15_upper_value ha hh)⟩
  exact ⟨j,ht,upper16_diameter hj (upper16_sound ha hh ht).1 hI⟩

end Selection