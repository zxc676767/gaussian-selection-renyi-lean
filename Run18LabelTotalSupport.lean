import Run18LabelTotalSum
import Orbit11Exception

/-! The number of optimizers of a specified support size includes all ties and all label choices. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

def labeltotal18By (upper : Bool) (n r : ℕ) (α h : ℝ) :=
  ∑ b ∈ newtonrows18Keys n with b.1+b.2.1+b.2.2 = r,
    labelorbit18Count upper n b.1 b.2.1 b.2.2 α h

theorem labeltotal18_support (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) (r : ℕ) :
    labeltotal18By upper n r α h =
      ((rootfull18Laws upper n α h).filter fun p => (positiveSupport p).card = r).card := by
  have he := labeltotal18_sum ha hh upper
    (fun p => if (positiveSupport p).card = r then (1 : ℕ) else 0)
    (fun k l m => if k+l+m = r then (1 : ℕ) else 0)
    (fun _ _ _ _ _ hp => by simp only [hp.size])
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] at he
  rw [labeltotal18By,Finset.sum_filter,he]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [smul_eq_mul,mul_ite,mul_one,mul_zero]

end Selection
