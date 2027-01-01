import Run18Normal

/-! A root belongs to a given layer exactly when its normalized
coordinate occurs among the occupied bins of its own row. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

variable {n k l d : ℕ} [NeZero n] {a h u : ℝ}

def run18Hits (n k l : ℕ) (a h : ℝ) (d : ℕ) : Finset ℝ :=
  ((Finset.range d).filter (fun j => Upper17Occupied n k l a h d j)).image
    (fun j => run18Normalize l (upper17Pick n k l a h d j))

theorem run18_hits_sound (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h)
    (B : Orbit11Block n k l (n-(k+l))) (hu : u ∈ run18Hits n k l a h d) :
    u ∈ run18Roots n k l (n-(k+l)) a h ∧ run18Ray a h B u ∈ upper17Roster n a h d := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hj,ho⟩ := Finset.mem_filter.mp hj
  have hj' := Finset.mem_range.mp hj
  obtain ⟨_,hv,he⟩ := upper17_pick_ok ha hh hr hj' ho
  obtain ⟨R,hq⟩ := run18_point ha hh hr B.bound hv he
  obtain ⟨σ,hσ⟩ := B.ray_orbit R.1.shape (R.1.scale ha).1
  refine ⟨R,upper17_roster_mem.mpr ⟨_,Finset.mem_image.mpr
    ⟨((k,l),j),upper17_bins_mem.mpr ⟨hr,hj',ho⟩,upper17_bin_point B.bound⟩,σ,?_⟩⟩
  rw [hq]
  exact hσ

theorem run18_hits_back (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (B : Orbit11Block n k l (n-(k+l)))
    (hu : u ∈ run18Roots n k l (n-(k+l)) a h)
    (hp : run18Ray a h B u ∈ upper17Roster n a h d) :
    u ∈ run18Hits n k l a h d := by
  obtain ⟨q,hq,σ,hσ⟩ := upper17_roster_mem.mp hp
  obtain ⟨⟨⟨r,s⟩,j⟩,ht,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hr,hj,ho⟩ := upper17_bins_mem.mp ht
  have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
  obtain ⟨_,hv,he⟩ := upper17_pick_ok ha hh hr hj ho
  obtain ⟨R,hV⟩ := run18_point ha hh hr H hv he
  rw [upper17_bin_point H,hV] at hσ
  obtain ⟨x,y,z,L,hl⟩ := run18_identify ha B hu.1
  obtain ⟨x',y',z',M,hm⟩ := R.1.identify ha H
  rw [hσ] at L
  obtain ⟨rfl,rfl,_,hf⟩ := L.identify (M.perm σ) a
  exact Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,ho⟩,hm.trans (hf.symm.trans hl.symm)⟩

end Selection

