import Run18Count

/-! Summation over the admissible rows. The formula counts labeled
maximizers, with every tie counted exactly once. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {a h : ℝ}

def run18Part (n : ℕ) [NeZero n] (a h : ℝ) (r : ℕ × ℕ) :=
  run18Winners n r.1 r.2 (n-(r.1+r.2)) a h

theorem run18_disjoint {r s : ℕ × ℕ} (hne : r ≠ s) :
    Disjoint (run18Part n a h r) (run18Part n a h s) := by
  apply Set.disjoint_left.mpr
  intro p hr hs
  have he := hr.2.unique hs.2
  exact hne (Prod.ext he.1 he.2.1)

theorem run18_union (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    {p : Fin n → ℝ | Orbit11Opt true a h p} =
      ⋃ r ∈ fill15UpperRows n h, run18Part n a h r := by
  ext q
  simp only [mem_setOf_eq,mem_iUnion]
  constructor
  · intro ho
    obtain ⟨k,l,hr,H,u,hu,_,σ,he⟩ := (fill15_upper_cover ha hh).mp ho
    have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
    refine ⟨(k,l),hr,ho,?_⟩
    rw [he]
    exact (S.pattern ha hu).perm σ
  rintro ⟨_,_,h⟩
  exact h.1

theorem run18_sum (ha : 1 < a) (s : Finset (ℕ × ℕ)) :
    (⋃ r ∈ s, run18Part n a h r).ncard = ∑ r ∈ s, (run18Part n a h r).ncard := by
  have hf := upper17_finite (n := n) ha h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd : Disjoint (run18Part n a h i) (⋃ r ∈ s, run18Part n a h r) := by
      apply Set.disjoint_left.mpr
      intro q hq hu
      obtain ⟨r,hr,hq'⟩ := mem_iUnion₂.mp hu
      exact Set.disjoint_left.mp (run18_disjoint (show i ≠ r from fun e => hi (e.symm ▸ hr))) hq hq'
    have h1 : (run18Part n a h i).Finite := hf.subset (fun _ hx => hx.1)
    have h2 : (⋃ r ∈ s, run18Part n a h r).Finite := by
      apply hf.subset
      intro q hq
      obtain ⟨_,_,hr⟩ := mem_iUnion₂.mp hq
      exact hr.1
    have he : (⋃ r ∈ insert i s, run18Part n a h r) =
        run18Part n a h i ∪ ⋃ r ∈ s, run18Part n a h r := by
      ext q
      simp only [mem_iUnion,Finset.mem_insert,mem_union]
      constructor
      · rintro ⟨r,hr,hq⟩
        rcases hr with rfl|hr
        · exact Or.inl hq
        exact Or.inr ⟨_,hr,hq⟩
      rintro (hq|⟨r,hr,hq⟩)
      · exact ⟨i,Or.inl rfl,hq⟩
      exact ⟨r,Or.inr hr,hq⟩
    rw [Finset.sum_insert hi,he,ncard_union_eq hd h1 h2,ih]

theorem run18_total (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard =
      ∑ r ∈ fill15UpperRows n h, n.choose r.1 * (n-r.1).choose r.2 *
        (run18Roots n r.1 r.2 (n-(r.1+r.2)) a h).ncard := by
  rw [run18_union ha hh,run18_sum ha]
  apply Finset.sum_congr rfl
  intro r hr
  have hn := (Finset.mem_filter.mp hr).2
  exact run18_row_count ha hh (k := r.1) (l := r.2) (m := n-(r.1+r.2))
    (by omega) (by omega)

end Selection

