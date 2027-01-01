import Run18BridgePair

/-! Second moments for an arbitrary finite linear combination. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m : ℕ}

theorem bridge18_sum (v : Fin m → ℝ) :
    Integrable (fun z => (∑ i, v i * z i)^2) (gaussianSpace m) ∧
      (∫ z, (∑ i, v i * z i)^2 ∂gaussianSpace m) = ∑ i, (v i)^2 := by
  let f := fun i j (z : Fin m → ℝ) => (v i*v j)*(z i*z j)
  have he (z : Fin m → ℝ) : (∑ i, v i*z i)^2 = ∑ i, ∑ j, f i j z := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by unfold f; ring)
  have hi (i j) (_ : j ∈ Finset.univ) : Integrable (f i j) (gaussianSpace m) :=
    (bridge18_pair i j).1.const_mul _
  have hj (i) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ∑ j, f i j z) (gaussianSpace m) :=
    integrable_finset_sum _ (hi i)
  simp_rw [he]
  refine ⟨integrable_finset_sum _ hj, ?_⟩
  rw [integral_finset_sum _ hj]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (hi i), Finset.sum_eq_single i]
  · simp only [f, integral_mul_left, (bridge18_pair i i).2, if_true, mul_one, sq]
  · intro j _ hj
    simp only [f, integral_mul_left, (bridge18_pair i j).2, if_neg (Ne.symm hj), mul_zero]
  · simp

end Selection
