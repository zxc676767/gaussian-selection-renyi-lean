import Run18GibbsLaw

/-! Rectangular coefficient arrays, including singular score laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ}

def gibbs18Lin (A : Fin n → Fin m → ℝ) (z : Fin m → ℝ) (i : Fin n) :=
  ∑ j, A i j * z j

theorem gibbs18_lin (A : Fin n → Fin m → ℝ) (i : Fin n) :
    Continuous (fun z => gibbs18Lin A z i) :=
  continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))

theorem gibbs18_int (A : Fin n → Fin m → ℝ) (i : Fin n) :
    Integrable (fun z => gibbs18Lin A z i) (gaussianSpace m) := by
  cases m with
  | zero => simp [gibbs18Lin]
  | succ m =>
    exact integrable_finset_sum _ (fun j _ => ((canonical_scores (m+1)).1 j).const_mul (A i j))

theorem gibbs18_shift (A : Fin n → Fin m → ℝ) (z : Fin m → ℝ)
    (j : Fin m) (i : Fin n) (t : ℝ) :
    gibbs18Lin A (Function.update z j t) i =
      gibbs18Lin A z i + A i j * (t-z j) := by
  have hs (l) : A i l * Function.update z j t l =
      A i l*z l + if l = j then A i j*(t-z j) else 0 := by
    by_cases h : l = j
    · subst l
      simp
      ring
    simp [h]
  simp only [gibbs18Lin,hs,Finset.sum_add_distrib]
  simp

theorem gibbs18_coord (A : Fin n → Fin m → ℝ) (z : Fin m → ℝ)
    (j : Fin m) (i : Fin n) :
    HasDerivAt (fun t => gibbs18Lin A (Function.update z j t) i) (A i j) (z j) := by
  simp_rw [gibbs18_shift]
  simpa using ((((hasDerivAt_id' (z j)).sub_const (z j)).const_mul (A i j)).const_add
    (gibbs18Lin A z i))

end Selection
