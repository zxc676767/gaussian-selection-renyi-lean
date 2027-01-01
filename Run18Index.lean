import Run18Stop

/-! Which winning roots collide in a half-open bin? -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

def run18Index (d : ℕ) (u : ℝ) := ⌊u*d⌋₊

def Run18Separate (n : ℕ) (a h : ℝ) (d : ℕ) : Prop :=
  ∀ k l, (k,l) ∈ fill15UpperRows n h →
    InjOn (run18Index d) (run18Roots n k l (n-(k+l)) a h)

variable {n k l m d j : ℕ} {a h u v : ℝ}

theorem run18_index (hd : 0 < d) (hu : u ∈ Ico (upper17L d j) (upper17R d j)) :
    run18Index d u = j := by
  have hd' := (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  exact (Nat.floor_eq_iff (show 0 ≤ u*d by
    exact (Nat.cast_nonneg _).trans ((div_le_iff₀ hd').mp hu.1))).mpr
    ⟨(div_le_iff₀ hd').mp hu.1,(lt_div_iff₀ hd').mp hu.2⟩

variable [NeZero n]

theorem run18_root_bin (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (hd : 0 < d)
    (hu : u ∈ run18Roots n k l (n-(k+l)) a h) :
    run18Index d u ∈ run18Bins n k l a h d := by
  have R := hu.1
  have ht : orbit11Track k l (n-(k+l)) a h u = fill15Upper n a h := by
    rw [orbit11Track,if_neg R.shape.right.ne',orbit11_direct_eq R.shape ha R.lo R.hi]
    exact hu.2.trans (fill15_upper_value ha hh).symm
  obtain ⟨j,hj,hI⟩ := upper17_bin_cover hd
    (show u ∈ Ioo (0:ℝ) 1 from ⟨R.shape.middle,R.shape.bound⟩)
  rw [run18_index hd hI]
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,?_⟩
  rcases hI.1.eq_or_lt with rfl|h₁
  · exact Or.inl ⟨R.shape.middle,ht⟩
  obtain ⟨hl,_,hb⟩ := upper17_bin_bounds hj
  have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
  exact Or.inr ((S.has_winner ha hl hb).mpr
    ⟨u,⟨h₁,hI.2⟩,ht.trans (fill15_upper_value ha hh)⟩)

theorem run18_selected_index (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (hl : 0 < l)
    (hu : u ∈ run18Hits n k l a h d) :
    upper17Pick n k l a h d (run18Index d u) = u := by
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hu
  obtain ⟨ht,ho⟩ := Finset.mem_filter.mp hj
  have hj' := Finset.mem_range.mp ht
  have hv := (upper17_pick_ok ha hh hr hj' ho).1
  rw [run18Normalize,if_neg hl.ne'] at he
  rw [← he,run18_index ((Nat.zero_le _).trans_lt hj') hv]

end Selection

