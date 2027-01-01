import Run18Index

/-! Exact criterion for an arbitrary positive layer. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

variable {n k l d : ℕ} [NeZero n] {a h u : ℝ}

theorem run18_no_collision (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hc : Upper17Complete n a h d) : Run18Separate n a h d := by
  intro k l hr u hu v hv he
  by_cases hl : l = 0
  · exact (hu.1.pair hl).trans (hv.1.pair hl).symm
  have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
  let B := Orbit11Block.canon H
  have hu' := run18_hits_back ha hh B hu ((hc _).mpr (run18_realize ha B hu).1)
  have hv' := run18_hits_back ha hh B hv ((hc _).mpr (run18_realize ha B hv).1)
  have tu := run18_selected_index ha hh hr (Nat.pos_of_ne_zero hl) hu'
  have tv := run18_selected_index ha hh hr (Nat.pos_of_ne_zero hl) hv'
  rw [he] at tu
  exact tu.symm.trans tv

theorem run18_hit_of_sep (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (hd : 0 < d)
    (hs : Run18Separate n a h d) (hr : (k,l) ∈ fill15UpperRows n h)
    (hu : u ∈ run18Roots n k l (n-(k+l)) a h) :
    u ∈ run18Hits n k l a h d := by
  let j := run18Index d u
  have hj : j ∈ run18Bins n k l a h d := run18_root_bin ha hh hr hd hu
  let v := run18Normalize l (upper17Pick n k l a h d j)
  have hv : v ∈ run18Hits n k l a h d := Finset.mem_image.mpr ⟨j,hj,rfl⟩
  have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
  have hv' := (run18_hits_sound ha hh hr (Orbit11Block.canon H) hv).1
  have huv : v = u := by
    by_cases hl : l = 0
    · exact (hv'.1.pair hl).trans (hu.1.pair hl).symm
    apply hs k l hr hv' hu
    obtain ⟨hj',ho⟩ := Finset.mem_filter.mp hj
    have hq := (upper17_pick_ok ha hh hr (Finset.mem_range.mp hj') ho).1
    rw [show v = upper17Pick n k l a h d j from if_neg hl]
    exact run18_index hd hq
  exact huv ▸ hv

theorem run18_collision_iff (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (hd : 0 < d) :
    Upper17Complete n a h d ↔ Run18Separate n a h d := by
  refine ⟨run18_no_collision ha hh,?_⟩
  intro hs p
  refine ⟨fun hq => upper17_sound ha hh (upper17_roster_mem.mp hq),?_⟩
  intro hp
  have hw : p ∈ {q : Fin n → ℝ | Orbit11Opt true a h q} := hp
  rw [run18_union ha hh] at hw
  obtain ⟨⟨k,l⟩,hr,hp'⟩ := mem_iUnion₂.mp hw
  have hn : k+l < n := (Finset.mem_filter.mp hr).2
  change p ∈ run18Winners n k l (n-(k+l)) a h at hp'
  obtain ⟨B,u,hu,he⟩ := run18_extract ha hh (Nat.sub_pos_of_lt hn) hp'
  rw [← he]
  exact (run18_hits_sound ha hh hr B (run18_hit_of_sep ha hh hd hs hr hu)).2

end Selection

