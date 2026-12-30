import Rank8Transport

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
namespace Selection
variable {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ} {α h : ℝ}

theorem rank_copy (hp : Law p) (hc : (positiveSupport p).card ≤ m) :
    ∃ q : Fin m → ℝ, Law q ∧ SameMasses p q := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin m)))
    (n := (positiveSupport p).card) (by simpa using hc)
  let e : ↥(positiveSupport p) ≃ ↥s := Fintype.equivOfCardEq (by simp [hs])
  let q := fun j => if hj : j ∈ s then p (e.symm ⟨j,hj⟩) else 0
  have hq (j : ↥s) : q j = p (e.symm j) := by simp [q,j.property]
  have hpos (j) (hj : j ∈ s) : 0 < q j := by
    rw [show q j = p (e.symm ⟨j,hj⟩) from hq ⟨j,hj⟩]
    exact mem_positiveSupport.mp (e.symm _).property
  have hz (j) (hj : j ∉ s) : q j = 0 := by simp [q,hj]
  have heq : positiveSupport q = s := by
    ext j
    rw [mem_positiveSupport]
    exact ⟨fun h => Classical.byContradiction fun hf => h.ne' (hz j hf),hpos j⟩
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · intro j
    by_cases h : j ∈ s
    · exact (hpos j h).le
    exact (hz j h).ge
  · rw [← sum_subset (subset_univ s) (fun j _ hj => hz j hj),
      ← Finset.sum_attach s q]
    have hr := e.symm.sum_comp (fun i => p i)
    simp_rw [← hq] at hr
    exact hr.trans ((rank_sum_attach hp p (fun _ h => h)).symm.trans hp.2)
  unfold SameMasses
  rw [heq]
  exact ⟨e,fun i => by rw [hq,e.symm_apply_apply]⟩

end Selection
