import Run18PivotRowsFinite
import Run18NewtonRowsResult

/-! A finite number of positive-order moments is sampled after the two zero-order integral counts have supplied the vector lengths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def pivotrows18Read (M N : ℕ) (μ ν : ℕ → ℝ) :=
  pivotrows18Finite (fun j : Fin M => μ (j.val+1)) (fun j : Fin N => ν (j.val+1))

theorem pivotrows18_read {ι : Type*} {S T : Finset ι} (hT : T ⊆ S) (a : ι → ℝ)
    (μ ν : ℕ → ℝ) (hv : ∀ j, μ j = ∑ i ∈ S, (a i)^j)
    (hw : ∀ j, ν j = ∑ i ∈ T, (a i)^j) :
    pivotrows18Read S.card T.card μ ν = signties18Sum S T a := by
  unfold pivotrows18Read
  rw [pivotrows18_finite hT a _ _ (fun j => hv (j.val+1)) (fun j => hw (j.val+1)),
    signties18_result hT]

def pivotrows18Count (upper : Bool) (n k l m : ℕ) (α h : ℝ) :=
  let μ := newtonrows18Global upper n α h
  let ν := newtonrows18Power upper n k l m α h
  pivotrows18Read ⌊μ 0⌋₊ ⌊ν 0⌋₊ μ ν

theorem pivotrows18_count (ha : 1 < α) (upper : Bool) (n k l m : ℕ) (h : ℝ) :
    pivotrows18Count upper n k l m α h = signrows18Count upper n k l m α h := by
  simp only [pivotrows18Count,newtonrows18_total ha,newtonrows18_size ha]
  exact pivotrows18_read (signrows18_sub upper n k l m α h) (signrows18Score upper α h)
    _ _ (newtonrows18_global ha upper n h) (newtonrows18_power ha upper n k l m h)

end Selection
