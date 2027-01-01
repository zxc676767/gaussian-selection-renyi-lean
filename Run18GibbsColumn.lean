import Run18GibbsLink
import Run18GibbsEnergy

/-! Summation over labels turns a column of derivatives
into a variance under the Gibbs probabilities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ} [NeZero n] {A : Fin n → Fin m → ℝ}
  {X : (Fin m → ℝ) → Fin n → ℝ} {c : ℝ}

theorem gibbs18_column (hx : Continuous X) (hd : Gibbs18Slices X A c) (l : Fin m) :
    (∫ z, ∑ i, gibbs18W (X z) i * z l * A i l ∂gaussianSpace m) =
      c * ∫ z, gibbs18Var (X z) (fun i => A i l) ∂gaussianSpace m := by
  let v := fun i => A i l
  change _ = c * ∫ z, ∑ i, gibbs18H (X z) v i * A i l ∂gaussianSpace m
  rw [integral_finset_sum _ (fun i _ => (gibbs18_wint hx i l).mul_const (A i l)),
    integral_finset_sum _ (fun i _ => (gibbs18_hint hx i v).mul_const (A i l)),Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_mul_right,integral_mul_right,gibbs18_link hx hd,mul_assoc]

omit [NeZero n] in
theorem gibbs18_expand (A : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    gibbs18Mean x (gibbs18Lin A z) = ∑ l, ∑ i, gibbs18W x i * z l * A i l := by
  rw [Finset.sum_comm]
  unfold gibbs18Mean gibbs18Lin
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Selection
