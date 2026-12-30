import GaussianCurvature
import FisherConvex

/-! Recover the strict bound on the Gaussian curvature from convexity
of a quadratically compensated integral on a one-sided interval. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem fisher_conclude (hp : Law p) (v : Fin n → ℝ) (x C A : ℝ) (hA : 0 < A)
    (hc : ConvexOn ℝ (Set.Ici x) (fun u =>
      Real.exp (C*(u-x)^2/2 - gaussianM p v (-x)*(u-x)) * gaussianJ p v u - (u-x)^2/2 * A)) :
    deriv (gaussianM p v) (-x) < C := by
  let m := gaussianM p v
  let J := gaussianJ p v
  let E := fun u => Real.exp (C*(u-x)^2/2 - m (-x)*(u-x))
  let L := fun u => C*(u-x) - m (-x) + m (-u)
  have hd (u : ℝ) : HasDerivAt (fun z : ℝ => z-x) 1 u :=
    (hasDerivAt_id' u).sub_const x
  have hq (u : ℝ) : HasDerivAt (fun z : ℝ => (z-x)^2/2) (u-x) u := by
    convert ((hd u).pow 2).div_const (2:ℝ) using 1
    norm_num
  have hE (u : ℝ) : HasDerivAt E (E u * (C*(u-x)-m (-x))) u := by
    have h : HasDerivAt (fun z => C*(z-x)^2/2 - m (-x)*(z-x)) (C*(u-x)-m (-x)) u := by
      simpa only [← mul_div_assoc, mul_one] using
        ((hq u).const_mul C).sub ((hd u).const_mul (m (-x)))
    exact h.exp
  have hJ (u : ℝ) : HasDerivAt J (J u * m (-u)) u := by
    have he : J u * m (-u) = deriv J u := by
      simp only [m, J, gaussianM, neg_neg]
      rw [mul_comm, div_mul_cancel₀ _ (gaussianJ_pos hp v u).ne']
    rw [he]
    exact (gaussianJ_differentiable hp v u).hasDerivAt
  have hF (u : ℝ) : HasDerivAt (fun z => E z * J z) (E u * J u * L u) u := by
    convert (hE u).mul (hJ u) using 1
    unfold L
    ring
  have hg (u : ℝ) : HasDerivAt (fun z => E z * J z - (z-x)^2/2 * A)
      (E u * J u * L u - (u-x)*A) u :=
    (hF u).sub ((hq u).mul_const A)
  have hL : HasDerivAt L (C - deriv m (-x)) x := by
    have hm : HasDerivAt m (deriv m (-x)) (-x) := ((gaussianM_smooth hp v).1 _).hasDerivAt
    simpa only [L,Function.comp_def,mul_one,mul_neg_one,sub_eq_add_neg] using
      (((hd x).const_mul C).sub_const (m (-x))).add (hm.comp x (hasDerivAt_id' x).neg)
  have h2 := ((hF x).mul hL).sub ((hd x).mul_const A)
  have ht := fisher_second (g := fun u => E u * J u * L u - (u-x)*A) hc hg h2
  have he : E x = 1 := by simp [E]
  have hl : L x = 0 := by simp [L]
  rw [he,hl] at ht
  have hpos : 0 < J x * (C - deriv m (-x)) := by linarith only [ht,hA]
  exact sub_pos.mp (pos_of_mul_pos_right hpos (gaussianJ_pos hp v x).le)

end Selection
