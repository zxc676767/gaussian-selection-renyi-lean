import Run18StarBoundPrice
import Run18MixMajor

/-! Integrated upper envelope, with the same payment as the original
dual functional. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}

def star18Envelope (p : Fin n → ℝ) (j : Fin n) (c x : Fin n → ℝ) :=
  x j + c j + ∑ i ∈ star18Set p j, star18Gap j i c x

theorem star18_envelope_int (p : Fin n → ℝ) (j : Fin n) (c : Fin n → ℝ) :
    Integrable (star18Envelope p j c) (gaussianSpace n) :=
  (((canonical_scores n).1 j).add (integrable_const (c j))).add
    (integrable_finset_sum _ (fun i _ => star18_gap_int j i c))

theorem star18_integral (hp : Law p) (hj : 0 < p j) (c : Fin n → ℝ) :
    (∫ x, star18Envelope p j c x ∂gaussianSpace n) - ∑ i, p i * c i =
      ∑ i ∈ star18Set p j,
        (p i * (c j - c i) + ∫ x, star18Gap j i c x ∂gaussianSpace n) := by
  obtain ⟨hz,hc,_⟩ := canonical_scores n
  have hg (i : Fin n) (_ : i ∈ star18Set p j) := star18_gap_int j i c
  have ha : Integrable (fun x => x j + c j) (gaussianSpace n) :=
    (hz j).add (integrable_const _)
  unfold star18Envelope
  rw [integral_add ha (integrable_finset_sum _ hg),
    integral_finset_sum _ hg,integral_add (hz j) (integrable_const _),hc j,integral_const,
    Finset.sum_add_distrib,star18_payment hp hj]
  simp
  ring

theorem star18_dominates (j : Fin n) (c x : Fin n → ℝ) (hi : 0 < p i) :
    x i + c i ≤ star18Envelope p j c x := by
  have hg (k : Fin n) (_ : k ∈ star18Set p j) : 0 ≤ star18Gap j k c x := le_max_right _ _
  unfold star18Envelope
  by_cases h : i = j
  · subst i
    exact le_add_of_nonneg_right (Finset.sum_nonneg hg)
  have hm : i ∈ star18Set p j := Finset.mem_erase.mpr ⟨h,mem_positiveSupport.mpr hi⟩
  have hb := (show x i - x j - (c j - c i) ≤ star18Gap j i c x from le_max_left _ _).trans
    (Finset.single_le_sum hg hm)
  linarith only [hb]

end Selection
