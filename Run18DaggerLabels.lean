import Run18FloorSpan
import RepeatLabel

noncomputable section
open Real Finset
namespace Selection

theorem dagger18_labels {n : ℕ} {p : Fin n → ℝ} (hp : Law p)
    (ht : (positiveMasses p).card ≤ 2) (he : ¬smallEnd p) :
    ∃ i j k : Fin n, 0 < p k ∧ p k = p j ∧ p j < p i ∧ j ≠ k ∧
      ∀ l, 0 < p l → p j ≤ p l := by
  obtain ⟨m,r,hm,_,x,y,hu⟩ := massPattern_small hp ht
  have hr : 1 < r := lt_of_not_ge fun h => he ⟨m,r,hm,h,x,y,hu⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (massClass p x).card by rw [hu.2.2.1]; exact hm)
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp
    (show 1 < (massClass p y).card by rw [hu.2.2.2.1];exact hr)
  have hh := mem_massClass.mp hj
  have hv := mem_massClass.mp hk
  refine ⟨i,j,k,hu.1.trans_eq hv.symm,hv.trans hh.symm,
    (hh.trans_lt hu.2.1).trans_eq (mem_massClass.mp hi).symm,hjk,?_⟩
  intro l hl
  rw [hh]
  rcases hu.2.2.2.2 l with h|h|h
  · exact hu.2.1.le.trans_eq h.symm
  · exact h.ge
  exact (hl.ne' h).elim

end Selection
