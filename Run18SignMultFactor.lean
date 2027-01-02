import Run18SignTaylorPoly

/-! After shifting the value z to zero, each copy contributes one factor X and the other factors have nonvanishing product at zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

def signmult18Count (S : Finset ι) (f : ι → ℝ) (z : ℝ) :=
  (S.filter fun i => f i = z).card

theorem signmult18_factor (S : Finset ι) (f : ι → ℝ) (z : ℝ) :
    ∃ q : ℝ[X], q.coeff 0 ≠ 0 ∧
      taylor z (signtaylor18P S f) = X ^ signmult18Count S f z * q := by
  let T := S.filter fun i => f i ≠ z
  have he : (∏ i ∈ S with f i = z, (X - C (f i))) =
      (X - C z) ^ signmult18Count S f z := by
    rw [signmult18Count,← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  refine ⟨taylor z (signtaylor18P T f),?_,?_⟩
  · rw [taylor_coeff_zero,signtaylor18P,eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hi).2.symm
  rw [signtaylor18P,← Finset.prod_filter_mul_prod_filter_not S (fun i => f i = z),
    he,taylor_mul]
  have hp (j : ℕ) : taylor z ((X-C z)^j) = X^j := by
    change taylorAlgHom z ((X-C z)^j) = X^j
    rw [map_pow]
    change (taylor z (X-C z))^j = X^j
    rw [map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  rw [hp]
  rfl

end Selection
