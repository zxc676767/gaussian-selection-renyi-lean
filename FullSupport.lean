import EntropyTransfer
import TransferWidth
import TailWinner
import StripUnion
import GaussianExtrema

/-! Full support in Theorem 17 by two explicit reassignments.
No assumption on differentiability of W, invertibility of a Hessian,
quadrature, or one-dimensional Gaussian threshold is needed. -/
noncomputable section
open MeasureTheory
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ} {α : ℝ}

theorem ordered_donors (hp : Law p) (ha : 1 < α) (hh : 0 < entropy α p)
    (c : Fin n → ℝ) :
    ∃ i j, i ≠ j ∧ 0 < p i ∧ p i ≤ p j ∧
      (p i = p j → max (c j - c i) 0 = 0) := by
  have hs := support_pos hp
  have hn := mt (entropy_eq_zero_iff hp ha).mpr hh.ne'
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
    (show 1 < (positiveSupport p).card by omega)
  have h₁ := mem_positiveSupport.mp hi
  have h₂ := mem_positiveSupport.mp hj
  rcases lt_trichotomy (p i) (p j) with hl|he|hg
  · exact ⟨i, j, hij, h₁, hl.le, fun h => (hl.ne h).elim⟩
  · rcases le_total (c j) (c i) with h|h
    · exact ⟨i, j, hij, h₁, he.le, fun _ => max_eq_right (sub_nonpos.mpr h)⟩
    exact ⟨j, i, hij.symm, h₂, he.ge, fun _ => max_eq_right (sub_nonpos.mpr h)⟩
  exact ⟨j, i, hij.symm, h₂, hg.le, fun h => (hg.ne h).elim⟩

variable [NeZero n]

theorem gaussian_improve_missing (hp : Law p) (ha : 1 < α) (hh : 0 < entropy α p)
    {k : Fin n} (hk : p k = 0) :
    ∃ q : Fin n → ℝ, Law q ∧ entropy α q ≤ entropy α p ∧
      gaussianWidth p < gaussianWidth q := by
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i x => x i
  have hm : ∀ i, Measurable (Z i) := fun i => measurable_pi_apply i
  obtain ⟨hz, hzero, ht⟩ := canonical_scores n
  obtain ⟨c, hmass, he, _⟩ := prescribed_selection hz hm hzero ht hp
  obtain ⟨i,j,hij,hi,hab,hc⟩ := ordered_donors hp ha hh c
  obtain ⟨K,hK,hnear⟩ := near_winner c hi hij
  obtain ⟨L, hL⟩ := budget_parameters ha hi hab (le_max_right _ _) hc hK
  obtain ⟨T, hT, hpos, hwin⟩ := tail_winner c hi hk L
  obtain ⟨N, v, hv, hbound, hs, hg, hgain⟩ := hL _ hpos
  let t : ℝ := 1/((N:ℝ)+1)
  have hu : 0 < K*t := mul_pos hK (by dsimp [t]; positivity)
  obtain ⟨S, hS, hB, hw⟩ := hnear N
  obtain ⟨hq, hle⟩ := insertion_entropy hp ha hij hi (hi.trans_le hab) hk hu hv hs hg
  refine ⟨_, hq, hle, ?_⟩
  have h := transfer_width hz (rule_measurable hm p c) hmass he hS hT hw hwin
    hu.le hv.le hB hbound
  exact (lt_add_of_pos_right _ hgain).trans_le ((add_assoc _ _ _).symm.trans_le h)


/-- First assertion of Theorem 17, for the actual Gaussian objective. -/
theorem gaussian_max_full_support (hp : Law p) (ha : 1 < α) {h : ℝ} (hh : 0 < h)
    (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∀ i, 0 < p i := by
  subst h
  have hc := ((gaussian_cap ha ⟨hh.le, entropy_le_log hp ha⟩ hp).mpr ⟨rfl, hm⟩).2
  intro i
  by_contra hn
  have hi := le_antisymm (le_of_not_gt hn) (hp.1 i)
  obtain ⟨q, hq, hle, hgt⟩ := gaussian_improve_missing hp ha hh hi
  exact (not_le_of_gt hgt) (isMaxOn_iff.mp hc q ⟨hq, hle⟩)

end Selection
