import Run18ShiftPairVector
import Run18ShiftPairMin
import Run18ShiftPairMax

/-! Pairwise necessary conditions for both global problems. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d : ℕ} {p : Fin d → ℝ} {i j : Fin d} {m t : ℝ}

theorem shiftpair18_uniform (hp : p ∈ shiftpair18Set d m)
    (ho : IsMinOn shiftpair18Cost (shiftpair18Set d m) p)
    (hi : 0 < p i) (hj : 0 < p j) : p i = p j := by
  have ht (k l : Fin d) (hk : 0 < p k) (hl : p k < p l) : False := by
    obtain ⟨t,ha,hb,hc⟩ := shiftpair18_min hk hl
    have h : k ≠ l := fun e => hl.ne (congrArg p e)
    have hu := isMinOn_iff.mp ho _ (shiftpair18_feasible hp h ha hb)
    have hv := sub_nonneg.mpr hu
    rw [shiftpair18_change p h t] at hv
    exact hc.not_le (sub_nonneg.mp hv)
  exact le_antisymm (le_of_not_gt (ht j i hj)) (le_of_not_gt (ht i j hi))

theorem shiftpair18_product (hp : p ∈ shiftpair18Set d m)
    (ho : IsMaxOn shiftpair18Cost (shiftpair18Set d m) p)
    (h : i ≠ j) (hl : p i ≤ p j) : p i*p j ≤ 1 ∧ (p i < p j → p i*p j = 1) := by
  have ht : ¬ ∃ t, 0 ≤ p i+t ∧ 0 ≤ p j-t ∧
      shiftpair18G (p i) (p j) 0 < shiftpair18G (p i) (p j) t := by
    rintro ⟨t,ha,hb,hc⟩
    have hu := isMaxOn_iff.mp ho _ (shiftpair18_feasible hp h ha hb)
    have hv := sub_nonpos.mpr hu
    rw [shiftpair18_change p h t] at hv
    exact hc.not_le (sub_nonpos.mp hv)
  have hu := le_of_not_gt fun hh => ht (shiftpair18_outward (hp.1 i) hl hh)
  exact ⟨hu,fun hx => le_antisymm hu (le_of_not_gt fun hh =>
    ht (shiftpair18_inward (hp.1 i) hx hh))⟩

end Selection
