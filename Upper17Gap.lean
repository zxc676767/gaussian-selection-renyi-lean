import Upper17Angle

noncomputable section
open Set Real
namespace Selection

/-- Winning angles on genuine three-level rows only. -/
def upper17Wins (n : ℕ) (α h : ℝ) (r : ℕ × ℕ) : Set ℝ :=
  {u | 0 < r.2 ∧ u ∈ Ioo (0:ℝ) 1 ∧
     orbit11Track r.1 r.2 (n-(r.1+r.2)) α h u = fill15Upper n α h}

def upper17Diffs (W : Set ℝ) := {t | ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ t = dist u v}

def upper17Gaps (n : ℕ) (α h : ℝ) : Set ℝ :=
  insert 2 (⋃ r ∈ (↑(fill15UpperRows n h) : Set (ℕ × ℕ)), upper17Diffs (upper17Wins n α h r))

def upper17Gap (n : ℕ) (α h : ℝ) := sInf (upper17Gaps n α h)

def upper17Stop (n : ℕ) (α h : ℝ) := ⌈2/upper17Gap n α h⌉₊

variable {n k l : ℕ} {α h u v : ℝ}

theorem upper17_gap_nonempty (n : ℕ) (α h : ℝ) : (upper17Gaps n α h).Nonempty :=
  ⟨2,Or.inl rfl⟩

theorem upper17_gap_pos {t : ℝ} (ht : t ∈ upper17Gaps n α h) : 0 < t := by
  rcases ht with rfl|ht
  · norm_num
  obtain ⟨_,ht⟩ := mem_iUnion.mp ht
  obtain ⟨_,u,_,v,_,hne,rfl⟩ := mem_iUnion.mp ht
  exact dist_pos.mpr hne

theorem upper17_gap_le (hr : (k,l) ∈ fill15UpperRows n h)
    (hu : u ∈ upper17Wins n α h (k,l)) (hv : v ∈ upper17Wins n α h (k,l)) (he : u ≠ v) :
    upper17Gap n α h ≤ dist u v :=
  csInf_le (show BddBelow (upper17Gaps n α h) from ⟨0,fun _ ht => (upper17_gap_pos ht).le⟩)
    (Or.inr (mem_iUnion.mpr ⟨(k,l),mem_iUnion.mpr ⟨hr,u,hu,v,hv,he,rfl⟩⟩))

theorem upper17_diff_finite {W : Set ℝ} (hf : W.Finite) : (upper17Diffs W).Finite := by
  refine ((hf.prod hf).image (fun q => dist q.1 q.2)).subset ?_
  rintro _ ⟨u,hu,v,hv,_,rfl⟩
  exact ⟨(u,v),⟨hu,hv⟩,rfl⟩

theorem upper17_rows_positive
    (hf : ∀ r ∈ fill15UpperRows n h, (upper17Wins n α h r).Finite) :
    0 < upper17Gap n α h := by
  have hG : (upper17Gaps n α h).Finite :=
    ((fill15UpperRows n h).finite_toSet.biUnion
      (fun r hr => upper17_diff_finite (hf r hr))).insert 2
  exact upper17_gap_pos (hG.isCompact.sInf_mem (upper17_gap_nonempty _ _ _))

variable [NeZero n]

theorem upper17_wins_finite (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hf : {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite) :
    ∀ r ∈ fill15UpperRows n h, (upper17Wins n α h r).Finite := by
  rintro ⟨k,l⟩ hr
  by_cases hl : 0 < l
  · have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
    apply Set.Finite.of_finite_image (f := fun u => orbit11Point α h u H)
    · apply hf.subset
      rintro _ ⟨u,⟨_,hu,he⟩,rfl⟩
      exact (fill15_upper ha hh).mpr ⟨k,l,hr,H,u,hu,he,Equiv.refl _,rfl⟩
    exact (upper17_inj ha hh hr hl H).mono (fun _ hu => hu.2.1)
  exact Set.finite_empty.subset fun _ hu => (hl hu.1).elim

end Selection