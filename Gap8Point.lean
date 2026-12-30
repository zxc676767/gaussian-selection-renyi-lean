import Gap8Chord

/-! A better curvature floor by comparison with a one-factor tilt. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap8_chord_combine {a b r : ℝ} (hr : 0 ≤ r)
    (ha : 0.635*r ≤ a) (hb : 0.635*r ≤ b*nearH r) :
    r^2/3 + r*(a+b) ≤ 4*a*b*nearH r := by
  have hp : 0 ≤ 0.635*r := by positivity
  have ha0 := hp.trans ha
  have hb0 : 0 ≤ b := by
    by_contra! hn
    exact not_lt_of_ge (hp.trans hb) (mul_neg_of_neg_of_pos hn (nearH_pos r))
  have hH : 1 ≤ nearH r := by unfold nearH; exact le_add_of_nonneg_right (by positivity)
  have ha' := ha.trans (le_mul_of_one_le_right ha0 hH)
  linarith only [mul_le_mul ha hb hp ha0,mul_le_mul_of_nonneg_left ha' hb0,
    mul_le_mul_of_nonneg_left hb ha0,sq_nonneg r]

theorem gap8_increment (s z r : ℝ) (hz : 2.14 ≤ millsL z)
    (he : millsL z = gaussianOmega (z-s)) :
    let a := millsL (z+r) - millsL z
    let b := gaussianOmega (z-s) - gaussianOmega (z+r-s)
    r^2/3+r*(a+b) ≤ 4*a*b*nearH r := by
  dsimp only
  rw [show z+r-s = z-s+r by ring]
  rcases le_total 0 r with hr|hr
  · have hl := (gap8_left_growth z hz r hr).2
    rw [sub_neg_eq_add] at hl
    have hR := (gap8_right_growth (z-s) (hz.trans_eq he) r hr).1
    exact gap8_chord_combine hr (by linarith only [hl]) hR
  have hr' := neg_nonneg.mpr hr
  have hl := (gap8_left_growth z hz (-r) hr').1
  rw [sub_neg_eq_add] at hl
  have hR := (gap8_right_growth (z-s) (hz.trans_eq he) (-r) hr').2
  rw [neg_neg] at hR
  have hu := gap8_chord_combine (a := -(gaussianOmega (z-s)-gaussianOmega (z-s+r))) hr'
    (by linarith only [hR]) hl
  rw [show nearH (-r) = nearH r from by simp [nearH]] at hu
  linarith only [hu]

theorem gap8_stein_algebra {a b r : ℝ}
    (hu : r^2/3+r*(a+b) ≤ 4*a*b*nearH r) :
    1 ≤ 4*a*b + nearSteinD r - (a+b)*nearStein r := by
  have h := nearH_pos r
  have hv : (1-nearSteinD r)*nearH r ≤ r^2/3 := by
    apply le_of_mul_le_mul_right _ h
    rw [mul_assoc,← sq,sub_mul,nearSteinD,div_mul_cancel₀ _ (sq_pos_of_pos h).ne']
    unfold nearH
    linarith only [sq_nonneg (r^2)]
  apply le_of_mul_le_mul_right _ h
  rw [sub_mul,mul_assoc (a+b),nearStein,div_mul_cancel₀ _ h.ne']
  linarith only [hu,hv]

theorem gap8_stein_point (s z t : ℝ) (hz : 2.14 ≤ millsL z)
    (he : millsL z = gaussianOmega (z-s)) :
    1 ≤ 4*nearProduct s (millsL z) t + nearSteinD (t-z) +
      (gaussianOmega (t-s) - millsL t)*nearStein (t-z) := by
  have h := gap8_increment s z (t-z) hz he
  dsimp only at h
  rw [show z+(t-z) = t by ring] at h
  have hu := gap8_stein_algebra h
  rw [← he] at hu
  unfold nearProduct
  linarith only [hu]

theorem gap8_single_floor {s : ℝ} (hs : 0 ≤ s)
    (hm : 3.14 ≤ gaussianM (nearUniform 1) 0 s) :
    1/4 ≤ deriv (gaussianM (nearUniform 1) 0) s := by
  obtain ⟨z,_,he⟩ := near_mode hs
  have hp := nearUniform_law (show 0 < 1 by decide)
  have ht : ∃ i, 0 < nearUniform 1 i ∧ (0 : Fin 1 → ℝ) i = 0 :=
    ⟨0,nearUniform_pos (show 0 < 1 by decide) _,rfl⟩
  have hu : gaussianReverseSum (nearUniform 1) 0 (z-s) = millsL z := by
    have hf : positiveSupport (nearUniform 1) = Finset.univ := by
      ext i
      exact iff_of_true (mem_positiveSupport.mpr (nearUniform_pos (show 0 < 1 by decide) i))
        (Finset.mem_univ i)
    rw [gaussianReverseSum,hf,he]
    simp
  have hl : 2.14 ≤ millsL z := by
    linarith only [hm,gap8_distance_one hp ht hs hu]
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
  have h5 := (h4.const_mul 4).add'' h2
  have hsum := integral_mono hi (h5.add'' h1) (by
    intro t
    change nearF s t ≤ 4 * P t + D t * nearF s t + A t * G t
    unfold P D A G
    linarith only [mul_le_mul_of_nonneg_left (gap8_stein_point s z t hl he) (nearF_pos s t).le])
  rw [hz',integral_add h5 h1, integral_add (h4.const_mul 4) h2,
    integral_mul_left,hparts] at hsum
  linarith only [hsum,hcov]


variable {n : ℕ} {p v : Fin n → ℝ} {α h t : ℝ}

theorem PriceSolution.gap8_quarter (hs : PriceSolution α h p v) (ht : 0 ≤ t)
    (hm : 3.14 ≤ gaussianM p v t) :
    1/4 ≤ deriv (gaussianM p v) t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨y,hy,_,he,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  exact (gap8_single_floor (ht.trans hy) (hm.trans_eq he.symm)).trans hd

end Selection
