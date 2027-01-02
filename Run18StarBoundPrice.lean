import Run18MixTwo
import Run18MixFace

/-! Prices relative to a distinguished active label. The distinguished
atom need not be largest. All sums omit zero coordinates. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}

def star18Set (p : Fin n → ℝ) (j : Fin n) := (positiveSupport p).erase j

def star18Gap (j i : Fin n) (c x : Fin n → ℝ) :=
  max (x i - x j - (c j - c i)) 0

def star18Cost (p : Fin n → ℝ) (j : Fin n) :=
  ∑ i ∈ star18Set p j, √2 * bin18G (p i)

theorem star18_mem (hp : Law p) (hj : 0 < p j) (hi : i ∈ star18Set p j) :
    i ≠ j ∧ p i ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
  refine ⟨hne,mem_positiveSupport.mp hm,?_⟩
  have hs := Finset.single_le_sum (f := p) (fun k _ => hp.1 k) hi
  have ht := Finset.sum_erase_add _ p (mem_positiveSupport.mpr hj)
  rw [sum_positiveSupport hp] at ht
  unfold star18Set at hs
  linarith only [hs,ht,hj]

theorem star18_payment (hp : Law p) (hj : 0 < p j) (c : Fin n → ℝ) :
    (∑ i ∈ star18Set p j, p i * (c j - c i)) = c j - ∑ i, p i * c i := by
  have he : (∑ i ∈ positiveSupport p, p i * c i) = ∑ i, p i * c i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [show p i = 0 from le_antisymm (le_of_not_gt (mt mem_positiveSupport.mpr hi))
      (hp.1 i),zero_mul]
  unfold star18Set
  rw [Finset.sum_erase_eq_sub (mem_positiveSupport.mpr hj)]
  simp only [sub_self,mul_zero,sub_zero,mul_sub,Finset.sum_sub_distrib,
    ←Finset.sum_mul,sum_positiveSupport hp,one_mul,he]

theorem star18_gap_int (j i : Fin n) (c : Fin n → ℝ) :
    Integrable (star18Gap j i c) (gaussianSpace n) := by
  have h := (canonical_scores n).1
  exact (((h i).sub (h j)).sub (integrable_const _)).pos_part

end Selection
