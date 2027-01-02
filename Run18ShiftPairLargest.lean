import Run18ShiftPairFace

/-! At a nonconstant maximum the exceptional coordinate is unique
and all the others are its reciprocal. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d : ℕ} {p : Fin d → ℝ} {i j : Fin d} {m t : ℝ}

theorem shiftpair18_largest (hp : p ∈ shiftpair18Set d m)
    (ho : IsMaxOn shiftpair18Cost (shiftpair18Set d m) p)
    (hh : ∀ k, p k ≤ p i) (hl : p j < p i) :
    1 < p i ∧ ∀ k, k ≠ i → p k = 1/p i := by
  have hi := (hp.1 j).trans_lt hl
  have h := (shiftpair18_product hp ho (fun e => hl.ne (congrArg p e)) hl.le).2 hl
  have ht : 1 < p i*p i := h.symm.trans_lt (mul_lt_mul_of_pos_right hl hi)
  have hu : 1 < p i := by
    by_contra! hle
    exact ht.not_le ((mul_le_of_le_one_right hi.le hle).trans hle)
  refine ⟨hu,?_⟩
  intro k hk
  obtain ⟨ha,hb⟩ := shiftpair18_product hp ho hk (hh k)
  apply (eq_div_iff hi.ne').mpr
  apply hb
  exact (hh k).lt_of_ne fun he => ht.not_le (by rwa [he] at ha)

theorem shiftpair18_shape [NeZero d] (hp : p ∈ shiftpair18Set d m)
    (ho : IsMaxOn shiftpair18Cost (shiftpair18Set d m) p) :
    (∀ i, p i = m/d) ∨
    ∃ i, 1 < p i ∧ ∀ k, k ≠ i → p k = 1/p i := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hh : ∀ k, p k ≤ p i := fun k => h k (Finset.mem_univ k)
  by_cases hc : ∀ k, p k = p i
  · have he := hp.2
    simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    left
    intro k
    rw [hc k,eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d:ℝ) ≠ 0),mul_comm,he]
  push_neg at hc
  obtain ⟨j,hj⟩ := hc
  exact Or.inr ⟨i,shiftpair18_largest hp ho hh ((hh j).lt_of_ne hj)⟩

end Selection
