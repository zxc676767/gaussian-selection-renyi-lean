import ScoreDerivGap
import MaxMixture

/-! The reflected logarithmic derivative and the remaining smoothness
inputs for the three-level test. -/
noncomputable section
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ}

theorem gaussianM_hasDerivAt (hp : Law p)
    (hj2 : Differentiable ℝ (deriv (gaussianJ p v))) (t : ℝ) :
    HasDerivAt (gaussianM p v)
      ((gaussianM p v t)^2 - deriv (deriv (gaussianJ p v)) (-t) / gaussianJ p v (-t)) t := by
  have hd := (gaussianJ_differentiable hp v (-t)).hasDerivAt
  have hne := (gaussianJ_pos hp v (-t)).ne'
  have hquot := ((hj2 (-t)).hasDerivAt.div hd hne).comp t (hasDerivAt_id' t).neg
  unfold gaussianM
  convert hquot using 1
  field_simp
  ring

theorem gaussianM_deriv_formula (hp : Law p)
    (hj2 : Differentiable ℝ (deriv (gaussianJ p v))) (t : ℝ) :
    deriv (gaussianM p v) t =
      (deriv (gaussianJ p v) (-t) / gaussianJ p v (-t))^2 -
        deriv (deriv (gaussianJ p v)) (-t) / gaussianJ p v (-t) :=
  (gaussianM_hasDerivAt hp hj2 t).deriv

theorem gaussianM_twice (hp : Law p)
    (hj2 : Differentiable ℝ (deriv (gaussianJ p v)))
    (hj3 : Differentiable ℝ (deriv (deriv (gaussianJ p v)))) :
    Differentiable ℝ (gaussianM p v) ∧ Differentiable ℝ (deriv (gaussianM p v)) := by
  have hm : Differentiable ℝ (gaussianM p v) :=
    fun t => (gaussianM_hasDerivAt hp hj2 t).differentiableAt
  refine ⟨hm,?_⟩
  have he : deriv (gaussianM p v) = fun t => (gaussianM p v t)^2 -
      deriv (deriv (gaussianJ p v)) (-t) / gaussianJ p v (-t) :=
    funext fun t => (gaussianM_hasDerivAt hp hj2 t).deriv
  rw [he]
  exact (hm.pow 2).sub ((hj3.comp differentiable_neg).div
    ((gaussianJ_differentiable hp v).comp differentiable_neg)
    (fun t => (gaussianJ_pos hp v (-t)).ne'))

theorem gaussianM_deriv_lt_sq (hp : Law p)
    (hj2 : Differentiable ℝ (deriv (gaussianJ p v))) (t : ℝ)
    (hpos : 0 < deriv (deriv (gaussianJ p v)) (-t)) :
    deriv (gaussianM p v) t < (gaussianM p v t)^2 := by
  rw [(gaussianM_hasDerivAt hp hj2 t).deriv]
  exact sub_lt_self _ (div_pos hpos (gaussianJ_pos hp v (-t)))

open Real Filter

theorem gaussianM_sqrt_identity (hp : Law p) (v : Fin n → ℝ) (t : ℝ) :
    gaussianM p v t * √(gaussianJ p v (-t)) =
      2 * deriv (fun x => √(gaussianJ p v x)) (-t) := by
  have h := gaussianJ_pos hp v (-t)
  have hs := Real.sqrt_pos.mpr h
  rw [((gaussianJ_differentiable hp v (-t)).hasDerivAt.sqrt h.ne').deriv, gaussianM]
  field_simp
  nlinarith [congrArg (fun z => 2 * deriv (gaussianJ p v) (-t) * z) (Real.sq_sqrt h.le)]

theorem gaussianM_sqrt_antitone (hp : Law p) (v : Fin n → ℝ) :
    Antitone (fun t => gaussianM p v t * √(gaussianJ p v (-t))) := by
  have hc := (gaussianJ_sqrt_strictConvex hp v).convexOn.monotoneOn_deriv
    (fun x _ => ((gaussianJ_differentiable hp v x).hasDerivAt.sqrt
      (gaussianJ_pos hp v x).ne').differentiableAt)
  intro x y hxy
  dsimp only
  rw [gaussianM_sqrt_identity hp,gaussianM_sqrt_identity hp]
  exact mul_le_mul_of_nonneg_left
    (hc (Set.mem_univ _) (Set.mem_univ _) (neg_le_neg hxy)) (by norm_num)

/-- The bound also holds with Lean's total derivative at a point where
the logarithmic derivative has not been shown differentiable. -/
theorem gaussianM_deriv_le_half_sq (hp : Law p) (v : Fin n → ℝ) (t : ℝ) :
    deriv (gaussianM p v) t ≤ (gaussianM p v t)^2 / 2 := by
  by_cases hd : DifferentiableAt ℝ (gaussianM p v) t
  · have hs := Real.sqrt_pos.mpr (gaussianJ_pos hp v (-t))
    have hu : HasDerivAt (fun x => √(gaussianJ p v (-x)))
        (-(gaussianM p v t * √(gaussianJ p v (-t))) / 2) t := by
      rw [gaussianM_sqrt_identity hp]
      have h := ((gaussianJ_differentiable hp v (-t)).hasDerivAt.sqrt
        (gaussianJ_pos hp v (-t)).ne').differentiableAt.hasDerivAt
      convert h.comp t (hasDerivAt_id' t).neg using 1
      ring
    have hprod : deriv (gaussianM p v) t * √(gaussianJ p v (-t)) +
        gaussianM p v t * (-(gaussianM p v t * √(gaussianJ p v (-t))) / 2) ≤ 0 := by
      apply le_of_tendsto (hd.hasDerivAt.mul hu).tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin] with u hu'
      change 0 < u at hu'
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hu'.le)
        (sub_nonpos.mpr (gaussianM_sqrt_antitone hp v (le_add_of_nonneg_right hu'.le)))
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_right hlt hs]
  rw [deriv_zero_of_not_differentiableAt hd]
  positivity

theorem gaussianM_deriv_strict (hp : Law p) (v : Fin n → ℝ) (t : ℝ) :
    deriv (gaussianM p v) t < (gaussianM p v t)^2 :=
  (gaussianM_deriv_le_half_sq hp v t).trans_lt (half_lt_self (sq_pos_of_pos
    (gaussianM_pos hp v t)))

end Selection
