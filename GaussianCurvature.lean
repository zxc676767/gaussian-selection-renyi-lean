import CurvatureUpper
import CurvatureLower
import GaussianLevels

/-! Common score on every Gaussian face. The two remaining scalar
tests are stated explicitly with no free derivative witnesses. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem gaussianM_range (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    0 < deriv (gaussianM p v) x ∧ deriv (gaussianM p v) x < 1 ∧
      deriv (gaussianM p v) x ≤ (gaussianM p v x)^2 / 2 :=
  ⟨gaussianM_deriv_pos hp v x, gaussianM_deriv_lt_one hp v x,
    gaussianM_deriv_le_half_sq hp v x⟩

theorem gaussianM_increasing (hp : Law p) (v : Fin n → ℝ) :
    StrictMono (gaussianM p v) := strictMono_of_deriv_pos (gaussianM_deriv_pos hp v)

theorem gaussianM_difference (hp : Law p) (v : Fin n → ℝ) :
    StrictAnti (fun t => gaussianM p v t - t) := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(((gaussianM_smooth hp v).1 t).hasDerivAt.sub (hasDerivAt_id' t)).deriv]
  exact sub_neg.mpr (gaussianM_deriv_lt_one hp v t)

theorem gaussianJ_log_strictConcave (hp : Law p) (v : Fin n → ℝ) :
    StrictConcaveOn ℝ univ (fun t => log (gaussianJ p v t)) := by
  have hd (x : ℝ) := ((gaussianJ_differentiable hp v x).hasDerivAt.log
    (gaussianJ_pos hp v x).ne')
  apply StrictAnti.strictConcaveOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  intro x y hxy
  rw [(hd x).deriv,(hd y).deriv]
  simpa only [gaussianM,neg_neg] using gaussianM_increasing hp v (neg_lt_neg hxy)

theorem PriceSolution.three_of_scalar_tests (hs : PriceSolution α h p v) (ha : 1 < α)
    (hshort : ∀ t : ℝ, 0 < t → gaussianM p v t ≤ 5 ∨ 5/4 ≤ gaussianM p v t - t →
      gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2 * (deriv (gaussianM p v) t)^2)
    (hlong : ∀ t : ℝ, 0 < t → 5 ≤ gaussianM p v t → gaussianM p v t - t ≤ 5/4 →
      logGap (gaussianJ p v) t < (gaussianM p v t)^2 * log (1+t/gaussianM p v t)) :
    (positiveMasses p).card ≤ 3 := by
  obtain ⟨_,_,hf⟩ := hs.affine ha
  obtain ⟨hm,hc⟩ := gaussianM_smooth hs.law v
  exact hf.gaussian_three_levels hs.law (fun t _ => (hm t).hasDerivAt)
    (fun t _ => (hc t).hasDerivAt)
    (fun t _ => ⟨gaussianM_deriv_pos hs.law v t, gaussianM_deriv_lt_one hs.law v t⟩)
    hshort hlong

theorem PriceSolution.four_contact (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    ∃ t : ℝ, 0 < t ∧ deriv m t = (α-1)*(m t)^2 ∧
      log (1+(α-1)*t*m t)/(α-1) ≤ logGap (gaussianJ p v) t ∧
      2*(deriv m t)^2 ≤ m t * deriv (deriv m) t := by
  obtain ⟨hm,hc⟩ := gaussianM_smooth hs.law v
  exact hs.four_forces_contact ha (fun t _ => gaussianLogGap_deriv hs.law v t)
    (fun t _ => (hm t).hasDerivAt) (fun t _ => (hc t).hasDerivAt)
    (fun t _ => gaussianM_pos hs.law v t) h4

end Selection
