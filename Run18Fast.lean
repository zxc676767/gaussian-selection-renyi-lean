import Run18Layer

/-! A finite weighted sum computing the size of an arbitrary layer.
This definition never forms the permutations of the candidate laws. -/
noncomputable section
open Real Set
namespace Selection

variable {n d : ℕ} [NeZero n] {a h : ℝ}

def run18Size (n : ℕ) (a h : ℝ) (d : ℕ) :=
  ∑ r ∈ fill15UpperRows n h, n.choose r.1 * (n-r.1).choose r.2 *
    (run18Hits n r.1 r.2 a h d).card

theorem run18_size_eq (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (d : ℕ) :
    run18Size n a h d = upper17Size n a h d := by
  classical
  let T := upper17Roster n a h d
  let s := fill15UpperRows n h
  let g := fun r => T.filter (fun p => p ∈ run18Part n a h r)
  have he : T = s.biUnion g := by
    ext p
    constructor
    · intro hp
      have ho : p ∈ {p : Fin n → ℝ | Orbit11Opt true a h p} :=
        upper17_sound ha hh (upper17_roster_mem.mp hp)
      rw [run18_union ha hh] at ho
      obtain ⟨r,hr,hp'⟩ := mem_iUnion₂.mp ho
      exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨hp,hp'⟩⟩
    intro hp
    obtain ⟨r,_,hp'⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hp').1
  have hd : (s : Set (ℕ × ℕ)).PairwiseDisjoint g := by
    intro r _ t _ hne
    apply Finset.disjoint_left.mpr
    intro q hr ht
    exact Set.disjoint_left.mp (run18_disjoint (n := n) (a := a) (h := h) hne)
      (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp ht).2
  change run18Size n a h d = T.card
  rw [he,Finset.card_biUnion hd,run18Size]
  apply Finset.sum_congr rfl
  rintro ⟨k,l⟩ hr
  have he' : (g (k,l) : Set (Fin n → ℝ)) = run18Slice n a h d (k,l) := by
    ext p
    exact (Finset.mem_filter.trans and_comm)
  simpa only [← he',ncard_coe_Finset] using (run18_slice_count ha hh hr d).symm

theorem run18_complete (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    run18Size n a h d = run18Size n a h (upper17BinLimit n a h) ↔
      Upper17Complete n a h d := by
  rw [run18_size_eq ha hh,run18_size_eq ha hh,upper17_size_iff ha hh]

theorem run18_exact (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hc : Upper17Complete n a h d) :
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = run18Size n a h d := by
  have he : {p : Fin n → ℝ | Orbit11Opt true a h p} =
      (upper17Roster n a h d : Set (Fin n → ℝ)) := Set.ext fun p => (hc p).symm
  rw [he,ncard_coe_Finset,run18_size_eq ha hh,upper17Size]

end Selection

