import Run18StarBoundDefect
import Run18StarRatePair

/-! Sum the estimate over the actual support, with the exact number
of distinct ordered pairs, including support sizes one and two. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j k : Fin n} {t L : ℝ}

variable {c : Fin n → ℝ}

theorem star18_row_int (s : Finset (Fin n)) (c : Fin n → ℝ) (j i : Fin n) :
    Integrable (fun x => star18Row s (fun k => star18Gap j k c x) i) (gaussianSpace n) :=
  integrable_finset_sum _ fun k _ => star18_pair_int j i k c

theorem star18_row (hl : 0 < L) (hs : ∀ i ∈ star18Set p j, L ≤ c j - c i)
    (hi : i ∈ star18Set p j) :
    (∫ x, star18Row (star18Set p j) (fun k => star18Gap j k c x) i ∂gaussianSpace n)
      ≤ (((star18Set p j).card - 1 : ℕ) : ℝ) * star18R L := by
  unfold star18Row
  have he (k : Fin n) (_ : k ∈ (star18Set p j).erase i) := star18_pair_int j i k c
  rw [integral_finset_sum _ he]
  apply le_trans (b := ∑ _k ∈ (star18Set p j).erase i, star18R L)
  · apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hk
    exact star18_pair hl (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hm).1
      hne.symm (hs i hi) (hs k hm)
  rw [Finset.sum_const,Finset.card_erase_of_mem hi,nsmul_eq_mul]

def star18Pairs (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ((star18Set p j).card : ℝ) * (((star18Set p j).card - 1 : ℕ) : ℝ)

theorem star18_sum (hl : 0 < L) (hs : ∀ i ∈ star18Set p j, L ≤ c j - c i) :
    (∫ x, star18Loss p j c x ∂gaussianSpace n) ≤ star18Pairs p j * star18R L := by
  unfold star18Loss
  have he (i : Fin n) (_ : i ∈ star18Set p j) := star18_row_int (star18Set p j) c j i
  rw [integral_finset_sum _ he]
  refine (Finset.sum_le_sum (fun _ hi => star18_row hl hs hi)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,star18Pairs,mul_assoc]

end Selection
