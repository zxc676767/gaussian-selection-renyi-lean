import GaussianCurvature

/-! A derivative formula and signed moment test on the actual Gaussian
integral. All score derivatives exist at every real argument. -/
noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem gaussianM_second_formula (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    deriv (deriv (gaussianM p v)) x =
      3 * gaussianM p v x * deriv (gaussianM p v) x - (gaussianM p v x)^3 +
        deriv (deriv (deriv (gaussianJ p v))) (-x) / gaussianJ p v (-x) := by
  have hd := ((gaussianM_smooth hp v).1 x).hasDerivAt
  have hj := ((gaussianJ_differentiable hp v (-x)).hasDerivAt.comp x
    (hasDerivAt_id' x).neg)
  have hk := ((gaussianJ_thrice hp v (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)
  have hl := (hd.pow 2).sub (hk.div hj (gaussianJ_pos hp v (-x)).ne')
  have he : deriv (gaussianM p v) = fun t => (gaussianM p v t)^2 -
      deriv (deriv (gaussianJ p v)) (-t) / gaussianJ p v (-t) :=
    funext fun t => (gaussianM_hasDerivAt hp (gaussianJ_twice hp v) t).deriv
  simp only [Function.comp_def] at hl
  rw [he, hl.deriv, he]
  simp only [gaussianM]
  have hn := (gaussianJ_pos hp v (-x)).ne'
  field_simp
  ring

theorem short_moment_iff (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    let m := gaussianM p v x
    let c := deriv (gaussianM p v) x
    let d := deriv (deriv (gaussianM p v)) x
    let J := gaussianJ p v
    m * d < 2 * c^2 ↔
      m * deriv (deriv (deriv J)) (-x) < J (-x) * (m^2-c) * (m^2-2*c) := by
  dsimp only
  rw [gaussianM_second_formula hp]
  have hj := gaussianJ_pos hp v (-x)
  field_simp
  rw [div_lt_iff₀ hj]
  constructor <;> intro h <;> linarith

theorem short_contact_iff (hp : Law p) (v : Fin n → ℝ) (x β : ℝ)
    (hc : deriv (gaussianM p v) x = β * (gaussianM p v x)^2) :
    let m := gaussianM p v x
    let J := gaussianJ p v
    m * deriv (deriv (gaussianM p v)) x < 2 * (deriv (gaussianM p v) x)^2 ↔
      deriv (deriv (deriv J)) (-x) < J (-x) * m^3 * (1-β) * (1-2*β) := by
  dsimp only
  have h := short_moment_iff hp v x
  dsimp only at h
  refine h.trans ?_
  rw [hc]
  conv_rhs => rw [← mul_lt_mul_iff_of_pos_left (gaussianM_pos hp v x)]
  ring_nf

end Selection
