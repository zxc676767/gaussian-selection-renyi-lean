import Run18GibbsPair

/-! For every vector of offsets the expected quadratic form in
the Gibbs weights is monotone in all squared row distances. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m r : ℕ}

def gibbs18Inc (A : Fin n → Fin m → ℝ) (i j : Fin n) :=
  ∑ l, (A i l-A j l)^2

def gibbs18Energy (x : Fin n → ℝ) (A : Fin n → Fin m → ℝ) :=
  ∑ l, gibbs18Var x (fun i => A i l)

variable [NeZero n]

theorem gibbs18_energy (x : Fin n → ℝ) (A : Fin n → Fin m → ℝ) :
    2*gibbs18Energy x A = ∑ i, ∑ j, gibbs18W x i * gibbs18W x j * gibbs18Inc A i j := by
  unfold gibbs18Energy gibbs18Inc
  rw [Finset.mul_sum]
  simp_rw [gibbs18_pair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)

theorem gibbs18_mono {A : Fin n → Fin m → ℝ} {B : Fin n → Fin r → ℝ}
    (hd : ∀ i j, gibbs18Inc A i j ≤ gibbs18Inc B i j) (x : Fin n → ℝ) :
    gibbs18Energy x A ≤ gibbs18Energy x B := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [gibbs18_energy,gibbs18_energy]
  have hw := (gibbs18_law x).1
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hd i j) (mul_nonneg (hw i) (hw j))

end Selection
