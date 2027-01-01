import Run18GibbsLaw

/-! Symmetrization of the variance of a coordinate under the
finite Gibbs law. All sums here are exact finite sums. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def gibbs18Var {n : ℕ} (x v : Fin n → ℝ) :=
  ∑ i, gibbs18W x i * (v i-gibbs18Mean x v) * v i

variable {n : ℕ} [NeZero n] (x v : Fin n → ℝ)

theorem gibbs18_center (i : Fin n) :
    v i - gibbs18Mean x v = ∑ j, gibbs18W x j * (v i - v j) := by
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,(gibbs18_law x).2,one_mul]
  rfl

theorem gibbs18_sum :
    gibbs18Var x v = ∑ i, ∑ j, gibbs18W x i * gibbs18W x j * (v i-v j) * v i := by
  unfold gibbs18Var
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [gibbs18_center,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem gibbs18_pair :
    2*gibbs18Var x v = ∑ i, ∑ j, gibbs18W x i * gibbs18W x j * (v i-v j)^2 := by
  rw [two_mul, gibbs18_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Selection
