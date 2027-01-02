import Run18TailUniformClosed

/-! A dimension-independent estimate for all nonnegative weighted
sums. All weights, points and cardinalities can vary simultaneously. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y M a ε : ℝ}

variable {g : ι → ℝ} {n : ℕ} {p : Fin n → ℝ} {Y : ι → Fin n → ℝ}

theorem tailunif18_bound (he : ∀ y ∈ Icc (0:ℝ) M, |tailcost18J u y| < ε)
    (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) (hp : ∀ k, p k ∈ Icc (0:ℝ) M) :
    |(∑ k, w k * tailcost18U u (p k)) - tailtay18C * (∑ k, w k * shiftpair18F (p k))| ≤
      ε * ∑ k, w k := by
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [mul_left_comm tailtay18C (w k),←mul_sub,abs_mul,abs_of_nonneg (hw k),mul_comm ε]
  exact mul_le_mul_of_nonneg_left (he _ (hp k)).le (hw k)

theorem tailunif18_weighted (hb : Tendsto b F (𝓝[>] 0)) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) (w p : Fin n → ℝ), (∀ k, 0 ≤ w k) →
      (∀ k, p k ∈ Icc (0:ℝ) M) →
      |(∑ k, w k * tailcost18U (b i) (p k)) - tailtay18C * (∑ k, w k * shiftpair18F (p k))| ≤
        ε * ∑ k, w k := by
  filter_upwards [tailunif18_closed hb M he] with i hi
  exact fun _ w _ hw hp => tailunif18_bound hi w hw hp

end Selection
