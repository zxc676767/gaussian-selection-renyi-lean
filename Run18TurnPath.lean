import Run18GibbsDiff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Circular interpolation keeps both endpoints regular.
The path need not have Gaussian marginals for the derivative formula. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {Ω : Type*}

def turn18Path (A B : Ω → Fin n → ℝ) (d : Fin n → ℝ) (t : ℝ) (z : Ω) (i : Fin n) :=
  cos t * A z i + sin t * B z i + d i

def turn18Grad (A B : Ω → Fin n → ℝ) (d : Fin n → ℝ) (t : ℝ) (z : Ω) :=
  -sin t * gibbs18Mean (turn18Path A B d t z) (A z) +
    cos t * gibbs18Mean (turn18Path A B d t z) (B z)

def turn18Bound (A B : Ω → Fin n → ℝ) (z : Ω) :=
  (∑ i, |A z i|) + ∑ i, |B z i|

variable [NeZero n] (A B : Ω → Fin n → ℝ) (d : Fin n → ℝ) (t : ℝ) (z : Ω)

theorem turn18_deriv :
    HasDerivAt (fun s => gibbs18F (turn18Path A B d s z)) (turn18Grad A B d t z) t := by
  let v := fun i => -sin t * A z i + cos t * B z i
  have hd (i : Fin n) : HasDerivAt (fun s => turn18Path A B d s z i) (v i) t :=
    (((hasDerivAt_cos t).mul_const (A z i)).add
      ((hasDerivAt_sin t).mul_const (B z i))).add_const (d i)
  convert gibbs18_diff (x := fun s => turn18Path A B d s z) hd using 1
  unfold turn18Grad gibbs18Mean
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by unfold v;ring)

theorem turn18_bound : |turn18Grad A B d t z| ≤ turn18Bound A B z := by
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (gibbs18_mean _ _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (gibbs18_mean _ _)

end Selection
