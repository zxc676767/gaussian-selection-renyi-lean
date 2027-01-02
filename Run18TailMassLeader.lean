import Run18TailMassAtom

/-! Deleting any largest coordinate leaves an entropy-bounded tail. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

theorem tailmass18_rest (hp : Law p) (j : Fin n) :
    ∑ i ∈ Finset.univ.erase j, p i = 1-p j := by
  rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ j),hp.2]

theorem tailmass18_pos (hp : Law p) (hj : ∀ i, p i ≤ p j) : 0 < p j := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (support_pos hp)
  exact (mem_positiveSupport.mp hi).trans_le (hj i)

theorem tailmass18_small (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (hj : ∀ i, p i ≤ p j) : 1-p j ≤ h := by
  have hh := (bandtest18_max hp (lt_add_of_pos_right _ hu) he (tailmass18_pos hp hj) hj).1
  linarith only [hh,Real.add_one_le_exp (-h)]

theorem tailmass18_each (hp : Law p) {i : Fin n} (hi : i ≠ j) :
    p i ≤ 1-p j := by
  rw [← tailmass18_rest hp]
  exact Finset.single_le_sum (f := p) (fun k _ => hp.1 k)
    (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)

theorem tailmass18_power (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h) :
    ∑ i, p i ^ (1+u) = exp (-(u*h)) := by
  rw [(entropy_fiber_eq_power hp (lt_add_of_pos_right _ hu) h).mp he]
  ring_nf

end Selection
