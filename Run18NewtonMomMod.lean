import Run18SignTaylorPoly
import Mathlib.Algebra.Polynomial.Div

/-! Reduction modulo the monic score polynomial preserves values on the indexed family. An empty family gives the empty trace. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {N : ℕ}

def newtonmom18Trace (N : ℕ) (P : ℝ[X]) (μ : ℕ → ℝ) (q : ℝ[X]) :=
  ∑ j ∈ Finset.range N, (q %ₘ P).coeff j * μ j

theorem newtonmom18_mod (S : Finset ι) (a : ι → ℝ) (q : ℝ[X])
    {i : ι} (hi : i ∈ S) :
    ∑ j ∈ Finset.range S.card, (q %ₘ signtaylor18P S a).coeff j * (a i)^j =
      q.eval (a i) := by
  have hm := signtaylor18_monic S a
  have hx : signtaylor18P S a ≠ 1 := by
    intro he
    have ht := signtaylor18_zero hi a
    rw [he,eval_one] at ht
    exact one_ne_zero ht
  have hd := natDegree_modByMonic_lt q hm hx
  rw [signtaylor18_degree] at hd
  rw [← eval_eq_sum_range' hd]
  have he := congrArg (eval (a i)) (modByMonic_add_div q hm)
  rw [eval_add,eval_mul,signtaylor18_zero hi a,zero_mul,add_zero] at he
  exact he

theorem newtonmom18_trace (S : Finset ι) (a : ι → ℝ) (μ : ℕ → ℝ)
    (hp : ∀ j, j < S.card → μ j = ∑ i ∈ S, (a i)^j) (q : ℝ[X]) :
    newtonmom18Trace S.card (signtaylor18P S a) μ q = ∑ i ∈ S, q.eval (a i) := by
  calc
    _ = ∑ j ∈ Finset.range S.card, ∑ i ∈ S, (q %ₘ signtaylor18P S a).coeff j * (a i)^j := by
      exact Finset.sum_congr rfl fun j hj => by rw [hp j (Finset.mem_range.mp hj),Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi => newtonmom18_mod S a q hi

end Selection
