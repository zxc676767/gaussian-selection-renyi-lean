import Upper16Finite

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {α h : ℝ}

theorem upper17_edge (ha : 1 < α) (hh : h ∉ Ioo 0 (log n)) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite := by
  let f := fun i : Fin n => fun j : Fin n => if i = j then (1:ℝ) else 0
  let q := fun _ : Fin n => ((n:ℝ)⁻¹)
  refine ((Set.finite_range f).insert q).subset ?_
  rintro p ⟨hp,he,_⟩
  have hI := (entropy_attainable_iff (NeZero.pos n) ha h).mp ⟨p,hp,he⟩
  rcases hI.2.eq_or_lt with rfl|hlt
  · exact Or.inl (funext ((entropy_eq_log_iff hp ha).mp he))
  have hz : entropy α p = 0 := he.trans (le_antisymm
    (le_of_not_gt fun hpos => hh ⟨hpos,hlt⟩) hI.1)
  have hc := (entropy_eq_zero_iff hp ha).mp hz
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  have hm := (entropy_eq_log_support_iff hp ha).mp (by rw [hc,hz]; simp)
  refine Or.inr ⟨i,?_⟩
  funext j
  by_cases e : i = j
  · subst j
    simpa [f,hc] using (hm i (by simp [hi])).symm
  have hj : p j = 0 := by
    apply le_antisymm _ (hp.1 _)
    apply le_of_not_gt
    intro hp'
    have hj' := mem_positiveSupport.mpr hp'
    rw [hi,Finset.mem_singleton] at hj'
    exact e hj'.symm
  simp [f,e,hj]

end Selection