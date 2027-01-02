import Run18StarBoundOverlap
import Run18StarBoundUpper

/-! Deterministic overlap control of the active-face surplus. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}

variable [NeZero n] {r : Fin n → Fin n}

def star18Loss (p : Fin n → ℝ) (j : Fin n) (c x : Fin n → ℝ) :=
  ∑ i ∈ star18Set p j, star18Row (star18Set p j) (fun k => star18Gap j k c x) i

theorem star18_defect (hj : 0 < p j) (hr : Active p r) (c x : Fin n → ℝ) :
    star18Envelope p j c x ≤ mix18Top r c x + star18Loss p j c x := by
  have ht (k : Fin n) (hk : 0 < p k) : x k + c k ≤ mix18Top r c x := by
    have hv := le_topValue (fun i => x (r i) + c (r i)) k
    rw [hr.2 k hk] at hv
    exact hv
  have hz := sub_nonneg.mpr (ht j hj)
  let a := fun i => star18Gap j i c x
  have ha (k : Fin n) (_ : k ∈ star18Set p j) : 0 ≤ a k := le_max_right _ _
  have hu (k : Fin n) (hk : k ∈ star18Set p j) :
      a k ≤ mix18Top r c x - (x j + c j) := by
    apply max_le _ hz
    have he := ht k (mem_positiveSupport.mp (Finset.mem_erase.mp hk).2)
    linarith only [he]
  have h := star18_overlap _ a ha hz hu
  change (∑ i ∈ star18Set p j, star18Gap j i c x) ≤
    mix18Top r c x - (x j + c j) + star18Loss p j c x at h
  unfold star18Envelope
  linarith only [h]

omit [NeZero n] in
theorem star18_loss_int (p : Fin n → ℝ) (j : Fin n) (c : Fin n → ℝ) :
    Integrable (star18Loss p j c) (gaussianSpace n) := by
  unfold star18Loss star18Row
  exact integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun k _ => (star18_gap_int j i c).inf (star18_gap_int j k c)

end Selection
