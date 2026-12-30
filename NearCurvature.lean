import NearPoint

/-! A uniform lower bound for the curvature of *every* normalized product.
The order of the Rényi constraint and the support size are irrelevant. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection

theorem near_single_floor {s : ℝ} (hs : 0 ≤ s) :
    1/10 ≤ deriv (gaussianM (nearUniform 1) 0) s := by
  obtain ⟨z,hz,he⟩ := near_mode hs
  let A := fun t => nearStein (t-z)
  let D := fun t => nearSteinD (t-z)
  let G := fun t => nearF s t * (gaussianOmega (t-s) - millsL t)
  let P := fun t => nearF s t * nearProduct s (millsL z) t
  have hA (t : ℝ) : HasDerivAt A (D t) t := by
    simpa only [A,D,Function.comp_def,mul_one] using
      (nearStein_deriv (t-z)).comp t ((hasDerivAt_id' t).sub_const z)
  have hF (t : ℝ) : HasDerivAt (nearF s) (G t) t := nearF_deriv s t
  have hAc := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hDc : Continuous D := by
    have hr : Continuous (fun t => (t-z)^2/9) :=
      ((continuous_id.sub continuous_const).pow 2).div_const _
    exact (continuous_const.sub hr).div ((continuous_const.add hr).pow 2)
      (fun t => (sq_pos_of_pos (nearH_pos (t-z))).ne')
  have hAb : ∃ C, ∀ t, ‖A t‖ ≤ C :=
    ⟨2,fun t => by rw [Real.norm_eq_abs]; exact (nearStein_bound _).1⟩
  have hDb : ∃ C, ∀ t, ‖D t‖ ≤ C :=
    ⟨1,fun t => by rw [Real.norm_eq_abs]; exact (nearStein_bound _).2⟩
  have hp := nearUniform_law (show 0 < 1 by decide)
  have hi : Integrable (nearF s) := (near_mass hp 0 s).1
  have hz' : (∫ t, nearF s t) = 1 := (near_mass hp 0 s).2
  have hg : Integrable G := by
    simpa only [G,nearF,mul_sub] using (nearMix_moments s).1.sub' (near_first hp 0 s).1
  have h1 := hg.bdd_mul hAc.aestronglyMeasurable hAb
  have h2 := hi.bdd_mul hDc.aestronglyMeasurable hDb
  have h3 := hi.bdd_mul hAc.aestronglyMeasurable hAb
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable hA hF h1 h2 h3
  obtain ⟨h4,hcov⟩ := near_covariance s (millsL z)
  change Integrable P at h4
  change (∫ t, P t) ≤ _ at hcov
  have h5 := (h4.const_mul 10).add'' h2
  have hsum := integral_mono hi (h5.add'' h1) (by
    intro t
    change nearF s t ≤ 10 * P t + D t * nearF s t + A t * G t
    unfold P D A G
    linarith only [mul_le_mul_of_nonneg_left (near_stein_point s z t hz he) (nearF_pos s t).le])
  rw [hz',integral_add h5 h1, integral_add (h4.const_mul 10) h2,
    integral_mul_left,hparts] at hsum
  linarith only [hsum,hcov]

variable {n : ℕ} {p v : Fin n → ℝ} {α h t : ℝ}

theorem near_curvature_floor (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (htop : ∃ i, 0 < p i ∧ v i = 0) (ht : 0 ≤ t) :
    1/10 ≤ deriv (gaussianM p v) t := by
  obtain ⟨y,hy,_,_,he⟩ := near_match_one hp hv htop t
  exact (near_single_floor (ht.trans hy)).trans he

theorem PriceSolution.near_curvature (hs : PriceSolution α h p v) (ht : 0 ≤ t) :
    1/10 ≤ deriv (gaussianM p v) t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  exact near_curvature_floor hs.law (fun i hi => (hv i hi).1) hs.top ht

theorem PriceSolution.near_order (hs : PriceSolution α h p v)
    (ha : 1 < α) (ha' : α ≤ 1+1/250) (h4 : 3 < (positiveMasses p).card) :
    ∃ t : ℝ, 0 < t ∧ 5 ≤ gaussianM p v t ∧ 5/4 < gaussianM p v t - t ∧
      1/10 ≤ (α-1)*(gaussianM p v t)^2 ∧
      deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2 := by
  obtain ⟨_,_,t,ht,_,_,_,_,_,hr,hc,_⟩ := hs.four_cut ha h4
  have hlow := (hs.near_curvature ht.1.le).trans_eq hc
  have hm : 5 ≤ gaussianM p v t := by
    by_contra! h
    have hsq : (gaussianM p v t)^2 < 25 := by nlinarith [gaussianM_pos hs.law v t]
    linarith only [hlow,hsq,mul_le_mul_of_nonneg_right (show α-1 ≤ 1/250 by linarith)
      (sq_nonneg (gaussianM p v t))]
  exact ⟨t,ht.1,hm,hr.resolve_left (fun h => not_lt_of_ge hm h.1),hlow,hc⟩

end Selection
